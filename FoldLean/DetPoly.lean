import FoldLean.Det

namespace FoldLean.Det

/-!
# FoldLean.DetPoly: High-Speed Packed-Exponent Polynomial Kernel for Determinant Identities

Represents multivariate polynomials over `Q` (`Int × Nat`) using:
- Base-16 packed `Nat` exponent vectors (`m1 + m2` for monomial multiplication in 1 GMP op)
- `(pos, neg) : Nat × Nat` integer numerators + `Nat` common denominator clearance (`DetExpr`)
- Bottom-up pairwise `mergePoly` (`O(N log N)`)

Allows Lean's kernel to verify `5x5` Desnanot-Jacobi, `4x8` Plücker, and `5x6`/`6x7`
Eagon-Northcott minor syzygies in seconds where built-in `grind` fails.
-/

abbrev DPoly := List (Nat × Nat × Nat)

def dMergeFuel : Nat → DPoly → DPoly → DPoly
  | 0, _, _ => []
  | _ + 1, [], p2 => p2
  | _ + 1, p1, [] => p1
  | k + 1, (m1, p1, n1) :: r1, (m2, p2, n2) :: r2 =>
    if m1 == m2 then
      let sp := p1 + p2
      let sn := n1 + n2
      if sp == sn then dMergeFuel k r1 r2
      else if sp > sn then (m1, sp - sn, 0) :: dMergeFuel k r1 r2
      else (m1, 0, sn - sp) :: dMergeFuel k r1 r2
    else if m1 > m2 then (m1, p1, n1) :: dMergeFuel k r1 ((m2, p2, n2) :: r2)
    else (m2, p2, n2) :: dMergeFuel k ((m1, p1, n1) :: r1) r2

def dMerge (p1 p2 : DPoly) : DPoly :=
  dMergeFuel (p1.length + p2.length + 1) p1 p2

def dNeg : DPoly → DPoly
  | [] => []
  | (m, p, n) :: rest => (m, n, p) :: dNeg rest

def dSub (p1 p2 : DPoly) : DPoly := dMerge p1 (dNeg p2)

def dScale (m p n : Nat) : DPoly → DPoly
  | [] => []
  | (m2, p2, n2) :: rest =>
    (m + m2, p * p2 + n * n2, p * n2 + n * p2) :: dScale m p n rest

def dMergeAdj : List DPoly → List DPoly
  | p1 :: p2 :: rest => dMerge p1 p2 :: dMergeAdj rest
  | ps => ps

def dMergeAllFuel : Nat → List DPoly → DPoly
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | k + 1, ps => dMergeAllFuel k (dMergeAdj ps)

def dMul (p1 p2 : DPoly) : DPoly :=
  if p2.isEmpty then []
  else
    let rows := p1.map fun (m, p, n) => dScale m p n p2
    dMergeAllFuel (rows.length + 1) rows

/-- AST for algebraic and determinant expressions over `Rat` (with integer coefficients). -/
inductive DetExpr where
  | const (p n : Nat)
  | var   (i : Nat)
  | neg   (e : DetExpr)
  | add   (a b : DetExpr)
  | sub   (a b : DetExpr)
  | mul   (a b : DetExpr)
  | det2  (a11 a12 a21 a22 : DetExpr)
  | det3  (a11 a12 a13 a21 a22 a23 a31 a32 a33 : DetExpr)
  | det4  (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : DetExpr)
  | det5  (a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
           a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 : DetExpr)
  deriving Repr

instance : Inhabited DetExpr := ⟨.const 0 0⟩

def dDet2 (a11 a12 a21 a22 : DPoly) : DPoly :=
  dSub (dMul a11 a22) (dMul a12 a21)

def dDet3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : DPoly) : DPoly :=
  dMerge (dSub (dMul a11 (dDet2 a22 a23 a32 a33)) (dMul a12 (dDet2 a21 a23 a31 a33)))
         (dMul a13 (dDet2 a21 a22 a31 a32))

def dDet4 (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : DPoly) : DPoly :=
  dSub (dMerge (dSub (dMul a11 (dDet3 a22 a23 a24 a32 a33 a34 a42 a43 a44))
                      (dMul a12 (dDet3 a21 a23 a24 a31 a33 a34 a41 a43 a44)))
               (dMul a13 (dDet3 a21 a22 a24 a31 a32 a34 a41 a42 a44)))
       (dMul a14 (dDet3 a21 a22 a23 a31 a32 a33 a41 a42 a43))

def dDet5 (a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
           a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 : DPoly) : DPoly :=
  dMerge
    (dSub (dMerge (dSub (dMul a11 (dDet4 a22 a23 a24 a25 a32 a33 a34 a35 a42 a43 a44 a45 a52 a53 a54 a55))
                        (dMul a12 (dDet4 a21 a23 a24 a25 a31 a33 a34 a35 a41 a43 a44 a45 a51 a53 a54 a55)))
                  (dMul a13 (dDet4 a21 a22 a24 a25 a31 a32 a34 a35 a41 a42 a44 a45 a51 a52 a54 a55)))
          (dMul a14 (dDet4 a21 a22 a23 a25 a31 a32 a33 a35 a41 a42 a43 a45 a51 a52 a53 a55)))
    (dMul a15 (dDet4 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 a51 a52 a53 a54))

/-- Compile `DetExpr` into normalized `DPoly` using packed base-16 monomials. -/
def compileDet : DetExpr → DPoly
  | .const p n => if p == n then [] else if p > n then [(0, p - n, 0)] else [(0, 0, n - p)]
  | .var i     => [(16 ^ i, 1, 0)]
  | .neg e     => dNeg (compileDet e)
  | .add a b   => dMerge (compileDet a) (compileDet b)
  | .sub a b   => dSub (compileDet a) (compileDet b)
  | .mul a b   => dMul (compileDet a) (compileDet b)
  | .det2 a11 a12 a21 a22 =>
    dDet2 (compileDet a11) (compileDet a12) (compileDet a21) (compileDet a22)
  | .det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 =>
    dDet3 (compileDet a11) (compileDet a12) (compileDet a13)
          (compileDet a21) (compileDet a22) (compileDet a23)
          (compileDet a31) (compileDet a32) (compileDet a33)
  | .det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 =>
    dDet4 (compileDet a11) (compileDet a12) (compileDet a13) (compileDet a14)
          (compileDet a21) (compileDet a22) (compileDet a23) (compileDet a24)
          (compileDet a31) (compileDet a32) (compileDet a33) (compileDet a34)
          (compileDet a41) (compileDet a42) (compileDet a43) (compileDet a44)
  | .det5 a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
          a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 =>
    dDet5 (compileDet a11) (compileDet a12) (compileDet a13) (compileDet a14) (compileDet a15)
          (compileDet a21) (compileDet a22) (compileDet a23) (compileDet a24) (compileDet a25)
          (compileDet a31) (compileDet a32) (compileDet a33) (compileDet a34) (compileDet a35)
          (compileDet a41) (compileDet a42) (compileDet a43) (compileDet a44) (compileDet a45)
          (compileDet a51) (compileDet a52) (compileDet a53) (compileDet a54) (compileDet a55)

def zipMax : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => max a b :: zipMax as bs

def zipAdd : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: zipAdd as bs

def unitBound : Nat → List Nat
  | 0 => [1]
  | n + 1 => 0 :: unitBound n

/-- Sound upper bound on the degree of every variable in `e` (`O(AST size)`). -/
def exprBounds : DetExpr → List Nat
  | .const _ _ => []
  | .var i     => unitBound i
  | .neg e     => exprBounds e
  | .add a b   => zipMax (exprBounds a) (exprBounds b)
  | .sub a b   => zipMax (exprBounds a) (exprBounds b)
  | .mul a b   => zipAdd (exprBounds a) (exprBounds b)
  | .det2 a11 a12 a21 a22 =>
    zipAdd (zipMax (exprBounds a11) (exprBounds a12))
           (zipMax (exprBounds a21) (exprBounds a22))
  | .det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 =>
    let r1 := zipMax (exprBounds a11) (zipMax (exprBounds a12) (exprBounds a13))
    let r2 := zipMax (exprBounds a21) (zipMax (exprBounds a22) (exprBounds a23))
    let r3 := zipMax (exprBounds a31) (zipMax (exprBounds a32) (exprBounds a33))
    zipAdd r1 (zipAdd r2 r3)
  | .det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 =>
    let r1 := zipMax (exprBounds a11) (zipMax (exprBounds a12) (zipMax (exprBounds a13) (exprBounds a14)))
    let r2 := zipMax (exprBounds a21) (zipMax (exprBounds a22) (zipMax (exprBounds a23) (exprBounds a24)))
    let r3 := zipMax (exprBounds a31) (zipMax (exprBounds a32) (zipMax (exprBounds a33) (exprBounds a34)))
    let r4 := zipMax (exprBounds a41) (zipMax (exprBounds a42) (zipMax (exprBounds a43) (exprBounds a44)))
    zipAdd r1 (zipAdd r2 (zipAdd r3 r4))
  | .det5 a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
          a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 =>
    let r1 := zipMax (exprBounds a11) (zipMax (exprBounds a12) (zipMax (exprBounds a13) (zipMax (exprBounds a14) (exprBounds a15))))
    let r2 := zipMax (exprBounds a21) (zipMax (exprBounds a22) (zipMax (exprBounds a23) (zipMax (exprBounds a24) (exprBounds a25))))
    let r3 := zipMax (exprBounds a31) (zipMax (exprBounds a32) (zipMax (exprBounds a33) (zipMax (exprBounds a34) (exprBounds a35))))
    let r4 := zipMax (exprBounds a41) (zipMax (exprBounds a42) (zipMax (exprBounds a43) (zipMax (exprBounds a44) (exprBounds a45))))
    let r5 := zipMax (exprBounds a51) (zipMax (exprBounds a52) (zipMax (exprBounds a53) (zipMax (exprBounds a54) (exprBounds a55))))
    zipAdd r1 (zipAdd r2 (zipAdd r3 (zipAdd r4 r5)))

def evalDetExpr (env : Nat → Rat) : DetExpr → Rat
  | .const p n => (p : Rat) - (n : Rat)
  | .var i     => env i
  | .neg e     => - evalDetExpr env e
  | .add a b   => evalDetExpr env a + evalDetExpr env b
  | .sub a b   => evalDetExpr env a - evalDetExpr env b
  | .mul a b   => evalDetExpr env a * evalDetExpr env b
  | .det2 a11 a12 a21 a22 =>
    det2 (evalDetExpr env a11) (evalDetExpr env a12) (evalDetExpr env a21) (evalDetExpr env a22)
  | .det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 =>
    det3 (evalDetExpr env a11) (evalDetExpr env a12) (evalDetExpr env a13)
         (evalDetExpr env a21) (evalDetExpr env a22) (evalDetExpr env a23)
         (evalDetExpr env a31) (evalDetExpr env a32) (evalDetExpr env a33)
  | .det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 =>
    det4 (evalDetExpr env a11) (evalDetExpr env a12) (evalDetExpr env a13) (evalDetExpr env a14)
         (evalDetExpr env a21) (evalDetExpr env a22) (evalDetExpr env a23) (evalDetExpr env a24)
         (evalDetExpr env a31) (evalDetExpr env a32) (evalDetExpr env a33) (evalDetExpr env a34)
         (evalDetExpr env a41) (evalDetExpr env a42) (evalDetExpr env a43) (evalDetExpr env a44)
  | .det5 a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
          a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 =>
    det5 (evalDetExpr env a11) (evalDetExpr env a12) (evalDetExpr env a13) (evalDetExpr env a14) (evalDetExpr env a15)
         (evalDetExpr env a21) (evalDetExpr env a22) (evalDetExpr env a23) (evalDetExpr env a24) (evalDetExpr env a25)
         (evalDetExpr env a31) (evalDetExpr env a32) (evalDetExpr env a33) (evalDetExpr env a34) (evalDetExpr env a35)
         (evalDetExpr env a41) (evalDetExpr env a42) (evalDetExpr env a43) (evalDetExpr env a44) (evalDetExpr env a45)
         (evalDetExpr env a51) (evalDetExpr env a52) (evalDetExpr env a53) (evalDetExpr env a54) (evalDetExpr env a55)

def listEnv (vals : List Rat) (i : Nat) : Rat :=
  vals.getD i 0

/-- Top-level zero-trust verifier: checks no base-16 exponent overflow and empty normalized DPoly. -/
def verifyDetExprZero (e : DetExpr) : Bool :=
  (exprBounds e).all (· < 16) && (compileDet e).isEmpty

end FoldLean.Det
