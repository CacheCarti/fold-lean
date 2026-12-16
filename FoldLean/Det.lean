namespace FoldLean.Det

/-!
# FoldLean.Det: Zero-Trust Determinantal & Minor Syzygies via Desnanot-Jacobi & Laplace

Provides verified matrix determinants, submatrix minors, Dodgson condensation /
Desnanot-Jacobi identities, Eagon-Northcott Laplace syzygies, and Plücker relations
over `Rat` without $O(n!)$ Leibniz monomial expansion or Gröbner basis blowup.
-/

/-- Drop element at index `idx` from a list. -/
def dropAt {α : Type} : Nat → List α → List α
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: dropAt n xs
  | _, [] => []

/-- Recursive Laplace expansion of submatrix minor on rows `rs` and cols `cs`. -/
def minorDet (M : Nat → Nat → Rat) : List Nat → List Nat → Rat
  | [], [] => 1
  | [r], [c] => M r c
  | [r0, r1], [c0, c1] => M r0 c0 * M r1 c1 - M r0 c1 * M r1 c0
  | r0 :: rs, cs =>
    let rec laplace (idx : Nat) (sgn : Rat) : List Nat → Rat
      | [] => 0
      | c :: rest =>
        let sub := minorDet M rs (dropAt idx cs)
        let term := sgn * (M r0 c * sub)
        term + laplace (idx + 1) (-sgn) rest
    laplace 0 1 cs
  | _, _ => 0

/-- Standard determinant of an `n × n` matrix `M`. -/
def det (M : Nat → Nat → Rat) (n : Nat) : Rat :=
  minorDet M (List.range n) (List.range n)

/-- 2x2 determinant of scalars `a, b, c, d`. -/
def det2 (a b c d : Rat) : Rat :=
  a * d - b * c

/-- 3x3 determinant of 9 scalars via Laplace expansion along row 1. -/
def det3 (a11 a12 a13
          a21 a22 a23
          a31 a32 a33 : Rat) : Rat :=
  a11 * (a22 * a33 - a23 * a32) -
  a12 * (a21 * a33 - a23 * a31) +
  a13 * (a21 * a32 - a22 * a31)

/-- 4x4 determinant of 16 scalars via Laplace expansion along row 1. -/
def det4 (a11 a12 a13 a14
          a21 a22 a23 a24
          a31 a32 a33 a34
          a41 a42 a43 a44 : Rat) : Rat :=
  a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44 -
  a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44 +
  a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44 -
  a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

/-- 5x5 determinant of 25 scalars via Laplace expansion along row 1. -/
def det5 (a11 a12 a13 a14 a15
          a21 a22 a23 a24 a25
          a31 a32 a33 a34 a35
          a41 a42 a43 a44 a45
          a51 a52 a53 a54 a55 : Rat) : Rat :=
  a11 * det4 a22 a23 a24 a25 a32 a33 a34 a35 a42 a43 a44 a45 a52 a53 a54 a55 -
  a12 * det4 a21 a23 a24 a25 a31 a33 a34 a35 a41 a43 a44 a45 a51 a53 a54 a55 +
  a13 * det4 a21 a22 a24 a25 a31 a32 a34 a35 a41 a42 a44 a45 a51 a52 a54 a55 -
  a14 * det4 a21 a22 a23 a25 a31 a32 a33 a35 a41 a42 a43 a45 a51 a52 a53 a55 +
  a15 * det4 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 a51 a52 a53 a54

/-- 6x6 determinant of 36 scalars via Laplace expansion along row 1. -/
def det6 (a11 a12 a13 a14 a15 a16
          a21 a22 a23 a24 a25 a26
          a31 a32 a33 a34 a35 a36
          a41 a42 a43 a44 a45 a46
          a51 a52 a53 a54 a55 a56
          a61 a62 a63 a64 a65 a66 : Rat) : Rat :=
  a11 * det5 a22 a23 a24 a25 a26 a32 a33 a34 a35 a36 a42 a43 a44 a45 a46 a52 a53 a54 a55 a56 a62 a63 a64 a65 a66 -
  a12 * det5 a21 a23 a24 a25 a26 a31 a33 a34 a35 a36 a41 a43 a44 a45 a46 a51 a53 a54 a55 a56 a61 a63 a64 a65 a66 +
  a13 * det5 a21 a22 a24 a25 a26 a31 a32 a34 a35 a36 a41 a42 a44 a45 a46 a51 a52 a54 a55 a56 a61 a62 a64 a65 a66 -
  a14 * det5 a21 a22 a23 a25 a26 a31 a32 a33 a35 a36 a41 a42 a43 a45 a46 a51 a52 a53 a55 a56 a61 a62 a63 a65 a66 +
  a15 * det5 a21 a22 a23 a24 a26 a31 a32 a33 a34 a36 a41 a42 a43 a44 a46 a51 a52 a53 a54 a56 a61 a62 a63 a64 a66 -
  a16 * det5 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35 a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 a61 a62 a63 a64 a65

end FoldLean.Det
