import FoldLean

open FoldLean

theorem demo_2v_3h (z1 z2 : Rat)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (h3 : 1 + z1 + z2 ≠ 0) :
    1 / (z1 * z2 * (1 + z1 + z2)) =
      1 / (z1 * z2) - 1 / (z1 * (1 + z1 + z2)) - 1 / (z2 * (1 + z1 + z2)) := by
  fold_pfd

theorem demo_4v_6h (z1 z2 z3 z4 : Rat)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (h3 : z3 ≠ 0) (h4 : z4 ≠ 0)
    (h5 : 1 + z1 + z2 ≠ 0) (h6 : 1 + z3 + z4 ≠ 0) :
    1 / (z1 * z2 * (1 + z1 + z2) * z3 * z4 * (1 + z3 + z4)) =
      (1 / (z1 * z2) - 1 / (z1 * (1 + z1 + z2)) - 1 / (z2 * (1 + z1 + z2))) *
      (1 / (z3 * z4) - 1 / (z3 * (1 + z3 + z4)) - 1 / (z4 * (1 + z3 + z4))) := by
  fold_pfd

#print axioms demo_4v_6h
