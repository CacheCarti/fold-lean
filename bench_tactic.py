import sys
import subprocess
import time
from pathlib import Path
from fold_oracle import compute_fold_certificate

sys.stdout.reconfigure(encoding="utf-8", errors="replace")


def emit_lean_rhs(cert, denom_strs):
  terms = []
  for m, (p, q) in cert["target"]:
    den_parts = []
    for i, pw in enumerate(m):
      if pw == 1:
        den_parts.append(f"({denom_strs[i]})")
      elif pw > 1:
        den_parts.append(f"({denom_strs[i]}) ^ {pw}")
    den_str = " * ".join(den_parts)
    if p == 1 and q == 1:
      terms.append(f"1 / ({den_str})")
    elif p == -1 and q == 1:
      terms.append(f"((-1 : Rat) / ({den_str}))")
    elif q == 1:
      terms.append(f"(({p} : Rat) / ({den_str}))")
    else:
      terms.append(f"((({p} : Rat) / {q}) / ({den_str}))")
  return " +\n      ".join(terms)


def run_lean_timed(code: str, filename: str, timeout_s: float = 20.0):
  Path(filename).write_text(code, encoding="utf-8")
  lake = str(Path.home() / ".elan" / "bin" / "lake.exe")
  t0 = time.perf_counter()
  try:
    proc = subprocess.run(
        [lake, "env", "lean", filename],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout_s,
    )
    dt = time.perf_counter() - t0
    return dt, proc.returncode, proc.stdout, proc.stderr
  except subprocess.TimeoutExpired:
    return timeout_s, -1, "", "TIMEOUT"


def main():
  cases = [
      ("demo_2v_3h", ["z1", "z2"], ["z1", "z2", "1 + z1 + z2"]),
      ("demo_4v_6h", ["z1", "z2", "z3", "z4"], ["z1", "z2", "1 + z1 + z2", "z3", "z4", "1 + z3 + z4"]),
      ("demo_5v_8h", ["z1", "z2", "z3", "z4", "z5"], ["z1", "z2", "1 + z1 + z2", "z1 + z2", "z3", "z4", "1 + z3 + z4 + z5", "z5"]),
      ("demo_6v_9h", ["z1", "z2", "z3", "z4", "z5", "z6"], ["z1", "z2", "1 + z1 + z2", "z3", "z4", "1 + z3 + z4", "z5", "z6", "1 + z5 + z6"]),
  ]
  if "--fold-one" in sys.argv:
    cases = [c for c in cases if c[0] in sys.argv[1:]]
    for name, vs, ds in cases:
      c = compute_fold_certificate(ds, vs)
      hyps = " ".join(f"(h{i} : ({d} : Rat) ≠ 0)" for i, d in enumerate(ds))
      lhs = " * ".join(f"({d})" for d in ds)
      rhs = emit_lean_rhs(c, ds)
      src = (
          "import FoldLean\nopen FoldLean\nset_option maxRecDepth 8192\nset_option trace.profiler true\n\n"
          f"theorem {name} ({' '.join(vs)} : Rat) {hyps} :\n"
          f"    1 / ({lhs}) =\n      {rhs} := by\n  fold_pfd\n\n"
          f"#print axioms {name}\n"
      )
      dt, rc, out, err = run_lean_timed(src, f"_prof_{name}.lean", timeout_s=28.0)
      print(f"[fold_pfd] {name}: total={dt:.2f}s rc={rc}")
      for ln in out.splitlines():
        if any(k in ln for k in ["elaborating proof", "Kernel", "depends on axioms", "fold_pfd", "ac_rfl", "error"]):
          print(" ", ln[:140])
      if err:
        print("  ERR:", err[:400])
    return
  if "--fold3" in sys.argv:
    cases = cases[:3]
  if "--single" in sys.argv:
    cases = [c for c in cases if c[0] in sys.argv[1:]]
    for name, vs, ds in cases:
      c = compute_fold_certificate(ds, vs)
      hyps = " ".join(f"(h{i} : ({d} : Rat) ≠ 0)" for i, d in enumerate(ds))
      lhs = " * ".join(f"({d})" for d in ds)
      rhs = emit_lean_rhs(c, ds)
      grind_src = (
          f"theorem {name}_grind ({' '.join(vs)} : Rat) {hyps} :\n"
          f"    1 / ({lhs}) =\n      {rhs} := by\n  grind\n"
      )
      dt_g, rc_g, _, _ = run_lean_timed(grind_src, f"_grind_{name}.lean", timeout_s=12.0)
      g_str = ">12.0s (TIMEOUT)" if rc_g == -1 else f"{dt_g:.2f}s (rc={rc_g})"
      print(f"[grind] {name}: {g_str}", flush=True)
    return

  # Measure all `fold_pfd` theorems in one single Lean session with `trace.profiler true`
  blocks = ["import FoldLean\nopen FoldLean\nset_option maxRecDepth 8192\nset_option trace.profiler true\n"]
  for name, vs, ds in cases:
    c = compute_fold_certificate(ds, vs)
    hyps = " ".join(f"(h{i} : ({d} : Rat) ≠ 0)" for i, d in enumerate(ds))
    lhs = " * ".join(f"({d})" for d in ds)
    rhs = emit_lean_rhs(c, ds)
    blocks.append(
        f"theorem {name} ({' '.join(vs)} : Rat) {hyps} :\n"
        f"    1 / ({lhs}) =\n      {rhs} := by\n  fold_pfd\n\n"
        f"#print axioms {name}\n"
    )
    print(f"[Oracle ready] {name}: {len(vs)}v/{len(ds)}h | steps={c['n_steps']} | nbc={c['n_nbc_terms']}", flush=True)

  dt_all, rc_all, out_all, err_all = run_lean_timed("\n".join(blocks), "_all_fold.lean", timeout_s=28.0)
  print(f"\n[All 4 fold_pfd theorems in 1 Lean run] total={dt_all:.2f}s | rc={rc_all}", flush=True)
  print(out_all)
  if err_all:
    print(err_all)


if __name__ == "__main__":
  main()
