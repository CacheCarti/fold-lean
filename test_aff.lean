import FoldLean

open FoldLean

theorem test_affine (z : Rat) (h1 : z ≠ 0) (h2 : z - 3 ≠ 0) :
    1 / (z * (z - 3)) = 1 / ((-3 : Rat) * z) + 1 / ((3 : Rat) * (z - 3)) := by
  fold_pfd
