import json
import subprocess
import time
from fractions import Fraction
from pathlib import Path

from fold_oracle import compute_fold_certificate


def rat_lean(pair):
  num, den = pair
  return f"(({num} : Int), ({den - 1} : Nat))"


def cert_to_lean_check(name: str, var_names: list[str], denom_strs: list[str], cert: dict) -> str:
  H_str = "[" + ", ".join("[" + ", ".join(rat_lean(x) for x in row) + "]" for row in cert["H"]) + "]"
  init_str = "[" + ", ".join(str(x) for x in cert["initM"]) + "]"
  step_strs = []
  for st in cert["steps"]:
    if st["kind"] == "keep":
      step_strs.append("FoldStep.keep")
    elif st["kind"] == "moveB":
      circ_s = "[" + ", ".join(f"({idx}, {rat_lean(lam)})" for idx, lam in st["circuit"]) + "]"
      step_strs.append(f"FoldStep.moveB {circ_s} {rat_lean(st['delta'])}")
    elif st["kind"] == "moveC":
      circ_s = "[" + ", ".join(f"({idx}, {rat_lean(lam)})" for idx, lam in st["circuitRest"]) + "]"
      step_strs.append(f"FoldStep.moveC {circ_s} {st['jMax']}")
  steps_str = "[" + ", ".join(step_strs) + "]"
  target_str = (
      "["
      + ", ".join(
          f"([" + ", ".join(str(e) for e in m) + f"], {rat_lean(c)})"
          for m, c in cert["target"]
      )
      + "]"
  )

  var_args = " ".join(var_names)
  hyp_args = " ".join(f"(h{i} : ({d} : Rat) ≠ 0)" for i, d in enumerate(denom_strs))
  vars_list = "[" + ", ".join(var_names) + "]"

  return f"""
theorem {name} ({var_args} : Rat) {hyp_args} :
    evalInvProd (({H_str}).map (evalAffine · {vars_list})) {init_str} =
      evalTerms (({H_str}).map (evalAffine · {vars_list})) {target_str} := by
  refine fold_dag_sound {H_str} {vars_list} {init_str} {steps_str} {target_str} rfl ?_ rfl
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  match j with
""" + "\n".join(
      f"  | {i} => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, evalAffine, evalAffine.dot, qToRat]; grind"
      for i in range(len(denom_strs))
  ) + f"\n  | n + {len(denom_strs)} => omega\n"


def main():
  cases = [
      ("pfd_2v_3h", ["z1", "z2"], ["z1", "z2", "1 + z1 + z2"]),
      ("pfd_4v_6h", ["z1", "z2", "z3", "z4"], ["z1", "z2", "1 + z1 + z2", "z3", "z4", "1 + z3 + z4"]),
      ("pfd_5v_8h", ["z1", "z2", "z3", "z4", "z5"], ["z1", "z2", "1 + z1 + z2", "z1 + z2", "z3", "z4", "1 + z3 + z4 + z5", "z5"]),
      ("pfd_6v_10h", ["z1", "z2", "z3", "z4", "z5", "z6"], ["z1", "z2", "1 + z1 + z2", "z3", "z4", "1 + z3 + z4", "z5", "z6", "1 + z5 + z6", "1 + z1 + z3 + z5"]),
  ]

  lean_blocks = [
      "import FoldLean.Core\nimport FoldLean.Q\nimport FoldLean.Proofs\nopen FoldLean\nset_option maxRecDepth 8192\n"
  ]
  for name, vs, ds in cases:
    t0 = time.perf_counter()
    cert = compute_fold_certificate(ds, vs)
    dt = time.perf_counter() - t0
    print(f"[Oracle] {name}: {dt*1000:.2f} ms | steps={cert['n_steps']} | nbc_terms={cert['n_nbc_terms']}")
    lean_blocks.append(cert_to_lean_check(name, vs, ds, cert))

  lean_blocks.append("#print axioms pfd_6v_10h\n")
  Path("BenchCerts.lean").write_text("\n".join(lean_blocks), encoding="utf-8")

  t1 = time.perf_counter()
  proc = subprocess.run(
      [str(Path.home() / ".elan" / "bin" / "lake.exe"), "env", "lean", "BenchCerts.lean"],
      capture_output=True,
      text=True,
  )
  dt_lean = time.perf_counter() - t1
  print(f"\n[Lean Kernel Check (all 4 theorems combined)]: {dt_lean:.3f}s | exit={proc.returncode}")
  if proc.stdout:
    print(proc.stdout.strip())
  if proc.stderr:
    print(proc.stderr.strip())


if __name__ == "__main__":
  main()
