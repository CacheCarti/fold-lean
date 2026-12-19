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



-- Affine denominator with constant: z - 3
theorem demo_affine_z_minus_3 (z : Rat) (h1 : z ≠ 0) (h2 : z - 3 ≠ 0) :
    1 / (z * (z - 3)) = (-1 / 3) / z + (1 / 3) / (z - 3) := by
  fold_pfd

-- Affine denominator with non-unit leading coefficient: 2*z + 1
theorem demo_affine_2z_plus_1 (z : Rat) (h1 : z ≠ 0) (h2 : 2 * z + 1 ≠ 0) :
    1 / (z * (2 * z + 1)) = 1 / z - 2 / (2 * z + 1) := by
  fold_pfd

-- Subtraction and swapped order on RHS
theorem demo_affine_sub_swapped (z : Rat) (h1 : z ≠ 0) (h2 : z - 3 ≠ 0) :
    1 / (z * (z - 3)) = (1 / 3) / (z - 3) - (1 / 3) / z := by
  fold_pfd

#print axioms demo_4v_6h
#print axioms demo_affine_z_minus_3
#print axioms demo_affine_2z_plus_1
#print axioms demo_affine_sub_swapped

