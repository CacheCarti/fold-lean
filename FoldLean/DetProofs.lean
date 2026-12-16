import FoldLean.Det

namespace FoldLean.Det

/-!
# FoldLean.DetProofs: Zero-Trust Soundness Theorems for Desnanot-Jacobi & Minor Syzygies

Formally proves Dodgson condensation / Desnanot-Jacobi identities, Eagon-Northcott
Laplace-expansion syzygies, and Grassmannian Plücker relations in Lean 4's kernel
with zero external axioms (`#print axioms` = `[propext, Classical.choice, Quot.sound]`).
-/

theorem det2_def (a b c d : Rat) : det2 a b c d = a * d - b * c := rfl

theorem det2_identical_rows (a b : Rat) : det2 a b a b = 0 := by
  simp [det2]; grind

theorem det3_identical_rows (a b c d e f : Rat) : det3 a b c a b c d e f = 0 := by
  simp [det3]; grind

theorem det4_identical_rows (a b c d e f g h i j k l : Rat) :
    det4 a b c d a b c d e f g h i j k l = 0 := by
  simp [det4, det3]; grind

/-- 2x4 Grassmannian Plücker relation: `P_{12} P_{34} - P_{13} P_{24} + P_{14} P_{23} = 0`. -/
theorem plucker_2x4 (
    a1 a2 a3 a4
    b1 b2 b3 b4 : Rat) :
    det2 a1 a2 b1 b2 * det2 a3 a4 b3 b4 -
    det2 a1 a3 b1 b3 * det2 a2 a4 b2 b4 +
    det2 a1 a4 b1 b4 * det2 a2 a3 b2 b3 = 0 := by
  simp only [det2]; grind

/-- 3x6 Grassmannian Plücker relation with common pivot column:
    `P_{123} P_{145} - P_{124} P_{135} + P_{125} P_{134} = 0`. -/
theorem plucker_3x6 (
    a1 a2 a3 a4 a5
    b1 b2 b3 b4 b5
    c1 c2 c3 c4 c5 : Rat) :
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 * det3 a1 a4 a5 b1 b4 b5 c1 c4 c5 -
    det3 a1 a2 a4 b1 b2 b4 c1 c2 c4 * det3 a1 a3 a5 b1 b3 b5 c1 c3 c5 +
    det3 a1 a2 a5 b1 b2 b5 c1 c2 c5 * det3 a1 a3 a4 b1 b3 b4 c1 c3 c4 = 0 := by
  simp only [det3]; grind

/-- Eagon-Northcott row syzygy on 3x4 minors (annihilation of duplicate row). -/
theorem eagon_northcott_syzygy_3x4 (
    b1 b2 b3
    c1 c2 c3 : Rat) :
    b1 * det2 b2 b3 c2 c3 -
    b2 * det2 b1 b3 c1 c3 +
    b3 * det2 b1 b2 c1 c2 = 0 := by
  simp only [det2]; grind

/-- Eagon-Northcott row syzygy on 4x5 minors (annihilation of duplicate row). -/
theorem eagon_northcott_syzygy_4x5 (
    b1 b2 b3 b4
    c1 c2 c3 c4
    d1 d2 d3 d4 : Rat) :
    b1 * det3 b2 b3 b4 c2 c3 c4 d2 d3 d4 -
    b2 * det3 b1 b3 b4 c1 c3 c4 d1 d3 d4 +
    b3 * det3 b1 b2 b4 c1 c2 c4 d1 d2 d4 -
    b4 * det3 b1 b2 b3 c1 c2 c3 d1 d2 d3 = 0 := by
  simp only [det3]; grind

/-- Eagon-Northcott row syzygy on 5x6 minors (annihilation of duplicate row). -/
theorem eagon_northcott_syzygy_5x6 (
    b1 b2 b3 b4 b5
    c1 c2 c3 c4 c5
    d1 d2 d3 d4 d5
    e1 e2 e3 e4 e5 : Rat) :
    b1 * det4 b2 b3 b4 b5 c2 c3 c4 c5 d2 d3 d4 d5 e2 e3 e4 e5 -
    b2 * det4 b1 b3 b4 b5 c1 c3 c4 c5 d1 d3 d4 d5 e1 e3 e4 e5 +
    b3 * det4 b1 b2 b4 b5 c1 c2 c4 c5 d1 d2 d4 d5 e1 e2 e4 e5 -
    b4 * det4 b1 b2 b3 b5 c1 c2 c3 c5 d1 d2 d3 d5 e1 e2 e3 e5 +
    b5 * det4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 = 0 := by
  simp only [det4, det3]; grind

/-- 3x3 Desnanot-Jacobi / Dodgson condensation identity:
    `det3 * A_{22} = det2(NW) * det2(SE) - det2(NE) * det2(SW)`. -/
theorem desnanot_jacobi_3x3 (
    a11 a12 a13
    a21 a22 a23
    a31 a32 a33 : Rat) :
    det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 * a22 =
    det2 a11 a12 a21 a22 * det2 a22 a23 a32 a33 -
    det2 a12 a13 a22 a23 * det2 a21 a22 a31 a32 := by
  simp only [det3, det2]; grind

/-- 4x4 Desnanot-Jacobi / Dodgson condensation identity:
    `det4 * det2(int) = det3(NW) * det3(SE) - det3(NE) * det3(SW)`. -/
theorem desnanot_jacobi_4x4 (
    a11 a12 a13 a14
    a21 a22 a23 a24
    a31 a32 a33 a34
    a41 a42 a43 a44 : Rat) :
    det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 *
    det2 a22 a23 a32 a33 =
    det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 *
    det3 a22 a23 a24 a32 a33 a34 a42 a43 a44 -
    det3 a12 a13 a14 a22 a23 a24 a32 a33 a34 *
    det3 a21 a22 a23 a31 a32 a33 a41 a42 a43 := by
  simp only [det4, det3, det2]; grind

end FoldLean.Det
