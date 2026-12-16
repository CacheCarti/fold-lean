import FoldLean
open FoldLean.Det
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000


/-!
# DemoDet: Zero-Trust Determinantal Syzygies & Minor Identities (`by fold_det`)

Demonstrates proving Dodgson condensation / Desnanot-Jacobi identities,
Eagon-Northcott Laplace syzygies, and Grassmannian Plücker relations with zero
extra axioms (`[propext, Classical.choice, Quot.sound]`).
-/

-- 1. 4x4 Desnanot-Jacobi condensation:
--    det4 * det2(int) = det3(NW) * det3(SE) - det3(NE) * det3(SW)
theorem demo_dj_4x4 (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Rat) :
    det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 *
    det2 a22 a23 a32 a33 =
    det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 *
    det3 a22 a23 a24 a32 a33 a34 a42 a43 a44 -
    det3 a12 a13 a14 a22 a23 a24 a32 a33 a34 *
    det3 a21 a22 a23 a31 a32 a33 a41 a42 a43 := by
  fold_det

#print axioms demo_dj_4x4

-- 2. 3x6 Grassmannian Plücker relation with common pivot:
--    P_{123} P_{145} - P_{124} P_{135} + P_{125} P_{134} = 0
theorem demo_plucker_3x6 (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 : Rat) :
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 * det3 a1 a4 a5 b1 b4 b5 c1 c4 c5 -
    det3 a1 a2 a4 b1 b2 b4 c1 c2 c4 * det3 a1 a3 a5 b1 b3 b5 c1 c3 c5 +
    det3 a1 a2 a5 b1 b2 b5 c1 c2 c5 * det3 a1 a3 a4 b1 b3 b4 c1 c3 c4 = 0 := by
  fold_det

#print axioms demo_plucker_3x6

-- 3. 5x6 Eagon-Northcott row-annihilation syzygy:
--    Evaluating row b on cofactors of 4x4 submatrix vanishes identically
theorem demo_eagon_northcott_5x6 (b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 d1 d2 d3 d4 d5 e1 e2 e3 e4 e5 : Rat) :
    b1 * det4 b2 b3 b4 b5 c2 c3 c4 c5 d2 d3 d4 d5 e2 e3 e4 e5 -
    b2 * det4 b1 b3 b4 b5 c1 c3 c4 c5 d1 d3 d4 d5 e1 e3 e4 e5 +
    b3 * det4 b1 b2 b4 b5 c1 c2 c4 c5 d1 d2 d4 d5 e1 e2 e4 e5 -
    b4 * det4 b1 b2 b3 b5 c1 c2 c3 c5 d1 d2 d3 d5 e1 e2 e3 e5 +
    b5 * det4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 = 0 := by
  fold_det

#print axioms demo_eagon_northcott_5x6

-- 4. Vanishing of 4x4 determinant with two identical rows:
theorem demo_det4_identical_rows (a b c d e f g h i j k l : Rat) :
    det4 a b c d a b c d e f g h i j k l = 0 := by
  fold_det

#print axioms demo_det4_identical_rows

-- 5. 4x8 Grassmannian Plücker relation (where Lean 4's built-in `grind` FAILS):
--    P_{1234} P_{1256} - P_{1235} P_{1246} + P_{1236} P_{1245} = 0
theorem demo_plucker_4x8 (
    a1 a2 a3 a4 a5 a6
    b1 b2 b3 b4 b5 b6
    c1 c2 c3 c4 c5 c6
    d1 d2 d3 d4 d5 d6 : Rat) :
    det4 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 *
      det4 a1 a2 a5 a6 b1 b2 b5 b6 c1 c2 c5 c6 d1 d2 d5 d6 -
    det4 a1 a2 a3 a5 b1 b2 b3 b5 c1 c2 c3 c5 d1 d2 d3 d5 *
      det4 a1 a2 a4 a6 b1 b2 b4 b6 c1 c2 c4 c6 d1 d2 d4 d6 +
    det4 a1 a2 a3 a6 b1 b2 b3 b6 c1 c2 c3 c6 d1 d2 d3 d6 *
      det4 a1 a2 a4 a5 b1 b2 b4 b5 c1 c2 c4 c5 d1 d2 d4 d5 = 0 := by
  fold_det

#print axioms demo_plucker_4x8

-- 6. 5x5 Desnanot-Jacobi condensation (where Lean 4's built-in `grind` FAILS):
--    det5 * det3(int) = det4(NW) * det4(SE) - det4(NE) * det4(SW)
theorem demo_dj_5x5 (
    a11 a12 a13 a14 a15
    a21 a22 a23 a24 a25
    a31 a32 a33 a34 a35
    a41 a42 a43 a44 a45
    a51 a52 a53 a54 a55 : Rat) :
    det5 a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
         a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 *
      det3 a22 a23 a24 a32 a33 a34 a42 a43 a44 =
    det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 *
      det4 a22 a23 a24 a25 a32 a33 a34 a35 a42 a43 a44 a45 a52 a53 a54 a55 -
    det4 a12 a13 a14 a15 a22 a23 a24 a25 a32 a33 a34 a35 a42 a43 a44 a45 *
      det4 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 a51 a52 a53 a54 := by
  fold_det

#print axioms demo_dj_5x5
