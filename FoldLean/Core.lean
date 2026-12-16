namespace FoldLean

/-!
# FoldLean.Core: Zero-Trust Kernel Verifier for FOLD NBC Partial Fractions

Uses `Q := Int × Nat` representing `p / (q + 1)` so denominators are always
strictly positive by construction and all arithmetic reduces natively via `rfl`
in Lean's kernel (`Int` + `Nat`) without `Rat.normalize` / `Nat.gcd` blocking.
-/

abbrev Q := Int × Nat

def qToRat (a : Q) : Rat :=
  (a.1 : Rat) / ((a.2 + 1 : Nat) : Rat)

def qZero : Q := (0, 0)
def qOne : Q := (1, 0)

def qIsZero (a : Q) : Bool := a.1 == 0

def qEq (a b : Q) : Bool :=
  a.1 * ((b.2 + 1 : Nat) : Int) == b.1 * ((a.2 + 1 : Nat) : Int)

def qAdd (a b : Q) : Q :=
  if a.2 == b.2 then (a.1 + b.1, a.2)
  else (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int), (a.2 + 1) * (b.2 + 1) - 1)

def qMul (a b : Q) : Q :=
  if a.1 == 0 || b.1 == 0 then (0, 0)
  else if a.2 == 0 && b.2 == 0 then (a.1 * b.1, 0)
  else (a.1 * b.1, (a.2 + 1) * (b.2 + 1) - 1)

def qDiv (a b : Q) : Q :=
  if b.1 == 0 then (0, 0)
  else if b.1 > 0 then (a.1 * ((b.2 + 1 : Nat) : Int), (a.2 + 1) * b.1.natAbs - 1)
  else (-(a.1 * ((b.2 + 1 : Nat) : Int)), (a.2 + 1) * b.1.natAbs - 1)

def evalAffine (v : List Q) (vars : List Rat) : Rat :=
  match v with
  | [] => 0
  | c :: ns =>
    let rec dot : List Q → List Rat → Rat
      | a :: as, x :: xs => qToRat a * x + dot as xs
      | _, _ => 0
    qToRat c + dot ns vars

def evalInvProd : List Rat → List Nat → Rat
  | h :: hs, p :: ps => (h⁻¹ ^ p) * evalInvProd hs ps
  | _, _ => 1

def evalTerms (hs : List Rat) : List (List Nat × Q) → Rat
  | [] => 0
  | (m, c) :: ts => qToRat c * evalInvProd hs m + evalTerms hs ts

def decAt : List Nat → Nat → List Nat
  | [], _ => []
  | p :: ps, 0 => (p - 1) :: ps
  | p :: ps, k + 1 => p :: decAt ps k

def incAt : List Nat → Nat → List Nat
  | [], _ => []
  | p :: ps, 0 => (p + 1) :: ps
  | p :: ps, k + 1 => p :: incAt ps k

def vecScale (s : Q) (v : List Q) : List Q :=
  v.map (qMul s ·)

def vecAdd : List Q → List Q → List Q
  | a :: as, b :: bs => qAdd a b :: vecAdd as bs
  | a :: as, [] => a :: as
  | [], b :: bs => b :: bs
  | [], [] => []

def vecLinearComb (H : List (List Q)) : List (Nat × Q) → List Q
  | [] => []
  | (idx, lam) :: rest =>
    vecAdd (vecScale lam (H.getD idx [])) (vecLinearComb H rest)

def checkConstVec (v : List Q) (delta : Q) : Bool :=
  match v with
  | [] => qIsZero delta
  | c :: rest => qEq c delta && rest.all qIsZero

def checkEqVec : List Q → List Q → Bool
  | a :: as, b :: bs => qEq a b && checkEqVec as bs
  | a :: as, [] => qIsZero a && as.all qIsZero
  | [], b :: bs => qIsZero b && bs.all qIsZero
  | [], [] => true

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def lexGt : List Nat → List Nat → Bool
  | a :: as, b :: bs => if a == b then lexGt as bs else a > b
  | _, _ => false

def mHigher (m1 m2 : List Nat) : Bool :=
  let s1 := sumNat m1
  let s2 := sumNat m2
  if s1 == s2 then lexGt m1 m2 else s1 > s2

def insertTerm (m : List Nat) (c : Q) : List (List Nat × Q) → List (List Nat × Q)
  | [] => if qIsZero c then [] else [(m, c)]
  | (m0, c0) :: rest =>
    if m == m0 then
      let c' := qAdd c0 c
      if qIsZero c' then rest else (m0, c') :: rest
    else if mHigher m m0 then
      if qIsZero c then (m0, c0) :: rest else (m, c) :: (m0, c0) :: rest
    else
      (m0, c0) :: insertTerm m c rest

inductive FoldStep where
  | keep : FoldStep
  | moveB (circuit : List (Nat × Q)) (delta : Q) : FoldStep
  | moveC (circuitRest : List (Nat × Q)) (jMax : Nat) : FoldStep
  deriving Repr

def applyMoveBChildren (m : List Nat) (c delta : Q) :
    List (Nat × Q) → List (List Nat × Q) → List (List Nat × Q)
  | [], acc => acc
  | (j, lam) :: rest, acc =>
    let acc' := insertTerm (decAt m j) (qMul c (qDiv lam delta)) acc
    applyMoveBChildren m c delta rest acc'

def applyMoveCChildren (m : List Nat) (c : Q) (jMax : Nat) :
    List (Nat × Q) → List (List Nat × Q) → List (List Nat × Q)
  | [], acc => acc
  | (j, lam) :: rest, acc =>
    let acc' := insertTerm (incAt (decAt m j) jMax) (qMul c lam) acc
    applyMoveCChildren m c jMax rest acc'

def checkPosAll (m : List Nat) (circ : List (Nat × Q)) : Bool :=
  circ.all fun (j, _) => m.getD j 0 > 0

def termsEq : List (List Nat × Q) → List (List Nat × Q) → Bool
  | [], [] => true
  | (m1, c1) :: r1, (m2, c2) :: r2 => (m1 == m2) && qEq c1 c2 && termsEq r1 r2
  | _, _ => false

def runSteps (H : List (List Q)) :
    List FoldStep → List (List Nat × Q) → List (List Nat × Q) → Option (List (List Nat × Q))
  | [], [], done => some done
  | [], _ :: _, _ => none
  | _ :: _, [], _ => none
  | FoldStep.keep :: steps, (m, c) :: active, done =>
    runSteps H steps active ((m, c) :: done)
  | FoldStep.moveB circ delta :: steps, (m, c) :: active, done =>
    if qIsZero delta then none
    else if !checkPosAll m circ then none
    else if !checkConstVec (vecLinearComb H circ) delta then none
    else
      let active' := applyMoveBChildren m c delta circ active
      runSteps H steps active' done
  | FoldStep.moveC circRest jMax :: steps, (m, c) :: active, done =>
    if !(jMax < H.length) then none
    else if !checkPosAll m circRest then none
    else if !checkEqVec (vecLinearComb H circRest) (H.getD jMax []) then none
    else
      let active' := applyMoveCChildren m c jMax circRest active
      runSteps H steps active' done

def verifyFoldDag (H : List (List Q)) (initM : List Nat)
    (steps : List FoldStep) (target : List (List Nat × Q)) : Bool :=
  match runSteps H steps [(initM, qOne)] [] with
  | some res => termsEq res target
  | none => false

end FoldLean

