"""FOLD-MB Oracle for Lean 4 (`fold_pfd`).

Zero-startup-overhead stdlib oracle for Lean 4's `fold_pfd` tactic:
when called with exact affine vectors `{"H": ..., "initM": ...}`, runs
the FOLD-MB Pass-1 topological circuit-peeling DAG using pure stdlib
integer/Fraction arithmetic (no `sympy` or `flint` import delay).
"""

from __future__ import annotations

import heapq
import json
import math
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def _rat_to_json_pair(q: Fraction) -> list[int]:
  q = Fraction(q)
  return [int(q.numerator), int(q.denominator)]


def _nullspace_1d_int(cols_normals: list[list[int]], r: int) -> list[int] | None:
  """Exact 1D right nullspace of r x k integer matrix over Q using Fraction RREF."""
  k = len(cols_normals)
  mat = [[Fraction(cols_normals[c][row]) for c in range(k)] for row in range(r)]
  pivots = []
  row = 0
  for col in range(k):
    if row >= r:
      break
    piv = None
    for r2 in range(row, r):
      if mat[r2][col] != 0:
        piv = r2
        break
    if piv is None:
      continue
    if piv != row:
      mat[row], mat[piv] = mat[piv], mat[row]
    pv = mat[row][col]
    mat[row] = [x / pv for x in mat[row]]
    for r2 in range(r):
      if r2 != row and mat[r2][col] != 0:
        f = mat[r2][col]
        mat[r2] = [mat[r2][c] - f * mat[row][c] for c in range(k)]
    pivots.append(col)
    row += 1

  if len(pivots) != k - 1:
    return None
  free_cols = [c for c in range(k) if c not in pivots]
  fcol = free_cols[0]
  vec = [Fraction(0)] * k
  vec[fcol] = Fraction(1)
  for r_idx, pcol in enumerate(pivots):
    vec[pcol] = -mat[r_idx][fcol]
  lcm_den = 1
  for x in vec:
    lcm_den = math.lcm(lcm_den, x.denominator)
  lam = [int(x * lcm_den) for x in vec]
  if lam[0] < 0:
    lam = [-x for x in lam]
  return lam


class FastArrangement:
  """Pure-stdlib FOLD hyperplane arrangement & minimal circuit finder."""

  def __init__(self, H_vecs: list[list[Fraction]]):
    self.M = len(H_vecs)
    self.r = len(H_vecs[0]) - 1 if H_vecs else 0
    self.scale_factors: list[int] = []
    self.normals: list[list[int]] = []
    self.consts: list[Fraction] = []
    for vec in H_vecs:
      c_q = vec[0]
      n_q = vec[1:]
      lcm_den = 1
      for x in n_q:
        lcm_den = math.lcm(lcm_den, x.denominator)
      self.scale_factors.append(lcm_den)
      self.normals.append([int(x * lcm_den) for x in n_q])
      self.consts.append(c_q * lcm_den)
    self._circuit_masks: list[tuple[int, int, tuple[int, ...], list[int], Fraction]] = []
    if self.M <= 12:
      self._compute_circuits_on(range(self.M))

  def _add_circuit(self, sub: tuple[int, ...], lam: list[int], delta_c: Fraction):
    sub_mask = 0
    for i in sub:
      sub_mask |= 1 << i
    bc_mask = 0
    for i in sub[:-1]:
      bc_mask |= 1 << i
    self._circuit_masks.append((sub_mask, bc_mask, sub, lam, delta_c))

  def _compute_circuits_on(self, indices):
    idx_list = sorted(indices)
    max_size = min(self.r + 1, len(idx_list))
    found_masks = [pm for pm, _, _, _, _ in self._circuit_masks]
    for size in range(2, max_size + 1):
      for sub in combinations(idx_list, size):
        smask = 0
        for i in sub:
          smask |= 1 << i
        if any((smask & pm) == pm for pm in found_masks):
          continue
        lam = _nullspace_1d_int([self.normals[i] for i in sub], self.r)
        if lam is not None:
          delta_c = sum((lam[j] * self.consts[sub[j]] for j in range(size)), Fraction(0))
          self._add_circuit(sub, lam, delta_c)
          found_masks.append(smask)

  def find_circuit_mask(self, supp_mask: int):
    for sub_mask, bc_mask, sub, lam, delta_c in self._circuit_masks:
      if delta_c != 0:
        if (supp_mask & sub_mask) == sub_mask:
          return sub, lam, delta_c
      else:
        if (supp_mask & bc_mask) == bc_mask:
          return sub, lam, delta_c
    if self.M > 12:
      active = [i for i in range(self.M) if (supp_mask >> i) & 1]
      self._compute_circuits_on(active)
      for sub_mask, bc_mask, sub, lam, delta_c in self._circuit_masks:
        if delta_c != 0:
          if (supp_mask & sub_mask) == sub_mask:
            return sub, lam, delta_c
        else:
          if (supp_mask & bc_mask) == bc_mask:
            return sub, lam, delta_c
    return None



def compute_fold_certificate_from_vectors(
    H_vecs: list[list[Fraction]],
    init_m: list[int],
) -> dict:
  """Run FOLD-MB Pass 1 directly from exact affine coefficient vectors [c, n_1, ..., n_r]."""
  arr = FastArrangement(H_vecs)
  init_tup = tuple(int(p) for p in init_m)
  return _run_arr_dag(arr, H_vecs, init_tup)


def _run_arr_dag(arr, H_vecs: list[list[Fraction]], init_tup: tuple[int, ...]) -> dict:
  active_map: dict[tuple[int, ...], Fraction] = {init_tup: Fraction(1)}
  heap: list[tuple[int, tuple[int, ...]]] = [(-sum(init_tup), tuple(-x for x in init_tup))]
  steps: list[dict] = []
  keep_items: list[tuple[list[int], Fraction]] = []

  while heap:
    _, neg_m = heapq.heappop(heap)
    m = tuple(-x for x in neg_m)
    coeff = active_map.pop(m, Fraction(0))
    if coeff == 0:
      continue

    supp_mask = 0
    for i, p in enumerate(m):
      if p > 0:
        supp_mask |= 1 << i

    matched = arr.find_circuit_mask(supp_mask)
    if matched is None:
      steps.append({"kind": "keep"})
      keep_items.append((list(m), coeff))
      continue

    sub, lam, delta_c = matched
    sf_lams = [Fraction(lam[k]) * Fraction(arr.scale_factors[i]) for k, i in enumerate(sub)]

    if delta_c != 0:
      dc_q = Fraction(delta_c)
      circ = [(int(i), sf_lams[k]) for k, i in enumerate(sub)]
      steps.append({
          "kind": "moveB",
          "circuit": [(idx, _rat_to_json_pair(l_q)) for idx, l_q in circ],
          "delta": _rat_to_json_pair(dc_q),
      })
      for idx, l_q in circ:
        ml = list(m)
        ml[idx] -= 1
        nm = tuple(ml)
        child_c = coeff * (l_q / dc_q)
        prev = active_map.get(nm, Fraction(0))
        if prev == 0:
          heapq.heappush(heap, (-sum(nm), tuple(-x for x in nm)))
        nxt = prev + child_c
        if nxt == 0:
          active_map.pop(nm, None)
        else:
          active_map[nm] = nxt
    else:
      i_max = int(sub[-1])
      l_max = sf_lams[-1]
      circ_rest = [(int(sub[k]), -sf_lams[k] / l_max) for k in range(len(sub) - 1)]
      steps.append({
          "kind": "moveC",
          "circuitRest": [(idx, _rat_to_json_pair(l_q)) for idx, l_q in circ_rest],
          "jMax": i_max,
      })
      for idx, l_q in circ_rest:
        ml = list(m)
        ml[idx] -= 1
        ml[i_max] += 1
        nm = tuple(ml)
        child_c = coeff * l_q
        prev = active_map.get(nm, Fraction(0))
        if prev == 0:
          heapq.heappush(heap, (-sum(nm), tuple(-x for x in nm)))
        nxt = prev + child_c
        if nxt == 0:
          active_map.pop(nm, None)
        else:
          active_map[nm] = nxt

  target_items = list(reversed(keep_items))
  return {
      "H": [[_rat_to_json_pair(x) for x in row] for row in H_vecs],
      "initM": list(init_tup),
      "steps": steps,
      "target": [[m, _rat_to_json_pair(c)] for m, c in target_items],
      "n_steps": len(steps),
      "n_nbc_terms": len(target_items),
  }


def compute_fold_certificate(
    denom_strs: list[str],
    var_names: list[str],
    init_m: list[int] | None = None,
) -> dict:
  _fold_mb_root = Path(__file__).resolve().parent.parent / "fold-mb"
  if _fold_mb_root.exists() and str(_fold_mb_root) not in sys.path:
    sys.path.insert(0, str(_fold_mb_root))
  import sympy as sp
  from fold_mb.arrangement import HyperplaneArrangement

  vars_z = tuple(sp.Symbol(v) for v in var_names)
  locals_map = {v: s for v, s in zip(var_names, vars_z)}
  forms = [(f"H{i}", sp.sympify(s, locals=locals_map)) for i, s in enumerate(denom_strs)]
  arr = HyperplaneArrangement(forms, vars_z)
  M = arr.M

  if init_m is None:
    init_m = [1] * M
  init_tup = tuple(int(p) for p in init_m)

  H_vecs: list[list[Fraction]] = []
  for i in range(M):
    sf = Fraction(sp.Rational(arr.scale_factors[i]).p, sp.Rational(arr.scale_factors[i]).q)
    c_orig = Fraction(sp.Rational(arr.consts[i]).p, sp.Rational(arr.consts[i]).q) / sf
    n_orig = [Fraction(int(n_ik), 1) / sf for n_ik in arr.normals[i]]
    H_vecs.append([c_orig] + n_orig)

  arr_fast = FastArrangement(H_vecs)
  return _run_arr_dag(arr_fast, H_vecs, init_tup)


def main():
  raw = sys.stdin.readline()
  if not raw.strip():
    raw = sys.stdin.read()
  if not raw.strip():
    return
  req = json.loads(raw)
  if "H" in req:
    H_vecs = [[Fraction(p, q) for p, q in row] for row in req["H"]]
    cert = compute_fold_certificate_from_vectors(H_vecs, req["initM"])
  else:
    cert = compute_fold_certificate(req["denoms"], req["vars"], req.get("initM"))
  print(json.dumps(cert))


if __name__ == "__main__":
  main()
