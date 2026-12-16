namespace FoldLean.BitVec

/-!
# FoldLean.BitVec: Zero-Trust O(gates log gates) Hardware Multiplier Verifier

Proves gate-level arithmetic circuit equivalence (e.g., Wallace / ripple multipliers)
by peeling gates in reverse topological order in `Z[x] / <x_i^2 - x_i>` using a
binary-trie polynomial bucket map keyed by `maxVar`, so Lean's kernel verifies
each gate in `O(log N)` instead of `O(N)` or SAT exponential blowup.
-/

/-- Gate operations supported by the FOLD hardware netlist verifier. -/
inductive GateOp where
  | buf | not | and | nand | xor | xnor | or | nor
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A single combinational logic gate `out = op(in0, in1)`. -/
structure Gate where
  op  : GateOp
  out : Nat
  in0 : Nat
  in1 : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Signed integer represented as `(pos, neg) : Nat × Nat` (`pos - neg`) so all kernel
    arithmetic uses primitive C++ `Nat` operations instead of `Int` inductive reduction. -/
abbrev Coeff := Nat × Nat

def cNorm (c : Coeff) : Coeff :=
  if c.1 >= c.2 then (c.1 - c.2, 0) else (0, c.2 - c.1)

def cIsZero (c : Coeff) : Bool := c.1 == c.2

def cAdd (a b : Coeff) : Coeff :=
  cNorm (a.1 + b.1, a.2 + b.2)

def cMul (a b : Coeff) : Coeff :=
  if (a.1 == a.2) || (b.1 == b.2) then (0, 0)
  else cNorm (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def cToInt (c : Coeff) : Int := (c.1 : Int) - (c.2 : Int)

/-- Binary trie keyed by `Nat` (LSB-first) for `O(log N)` kernel lookup/update. -/
inductive Trie (α : Type) where
  | empty : Trie α
  | node  : Option α → Trie α → Trie α → Trie α
  deriving Repr

def trieGetAux {α : Type} : Nat → Trie α → Nat → Option α
  | _, .empty, _ => none
  | 0, .node v _ _, _ => v
  | d + 1, .node v l r, n =>
    if n == 0 then v
    else if n % 2 == 0 then trieGetAux d l (n / 2)
    else trieGetAux d r (n / 2)

def trieGet {α : Type} (t : Trie α) (n : Nat) : Option α :=
  trieGetAux 20 t n

def trieSetAux {α : Type} : Nat → Trie α → Nat → Option α → Trie α
  | 0, .empty, _, val => .node val .empty .empty
  | 0, .node _ l r, _, val => .node val l r
  | d + 1, .empty, n, val =>
    if n == 0 then .node val .empty .empty
    else if n % 2 == 0 then .node none (trieSetAux d .empty (n / 2) val) .empty
    else .node none .empty (trieSetAux d .empty (n / 2) val)
  | d + 1, .node v l r, n, val =>
    if n == 0 then .node val l r
    else if n % 2 == 0 then .node v (trieSetAux d l (n / 2) val) r
    else .node v l (trieSetAux d r (n / 2) val)

def trieSet {α : Type} (t : Trie α) (n : Nat) (val : Option α) : Trie α :=
  trieSetAux 20 t n val

/-- Strictly descending square-free monomial `List Nat`. -/
abbrev Monom := List Nat

def mergeMonomFuel : Nat → Monom → Monom → Monom
  | 0, _, _ => []
  | _ + 1, [], bs => bs
  | _ + 1, a :: as, [] => a :: as
  | k + 1, a :: as, b :: bs =>
    if a == b then a :: mergeMonomFuel k as bs
    else if a > b then a :: mergeMonomFuel k as (b :: bs)
    else b :: mergeMonomFuel k (a :: as) bs

/-- Merge two strictly descending monomials, enforcing `x_i^2 = x_i` (`x * x = x`). -/
def mergeMonom (m1 m2 : Monom) : Monom :=
  mergeMonomFuel (m1.length + m2.length + 1) m1 m2

/-- Lexicographical order on strictly descending `Monom`s. -/
def monomGt : Monom → Monom → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: as, b :: bs =>
    if a == b then monomGt as bs else a > b

/-- Sorted polynomial within a single `maxVar` bucket. -/
abbrev Poly := List (Monom × Coeff)

def addTermToPoly (m : Monom) (c : Coeff) : Poly → Poly
  | [] => if cIsZero c then [] else [(m, c)]
  | (m0, c0) :: rest =>
    if m == m0 then
      let c' := cAdd c0 c
      if cIsZero c' then rest else (m0, c') :: rest
    else if monomGt m m0 then
      if cIsZero c then (m0, c0) :: rest else (m, c) :: (m0, c0) :: rest
    else
      (m0, c0) :: addTermToPoly m c rest

/-- Bucketed polynomial: `constAcc` stores `[]`, and `buckets` stores `v + 1 -> Poly`. -/
structure BucketPoly where
  constAcc : Coeff
  buckets  : Trie Poly

def bpEmpty : BucketPoly := ⟨(0, 0), .empty⟩

def bpAddTerm (bp : BucketPoly) (m : Monom) (c : Coeff) : BucketPoly :=
  if cIsZero c then bp
  else match m with
    | [] => { bp with constAcc := cAdd bp.constAcc c }
    | v :: _ =>
      let cur : Poly := match trieGet bp.buckets (v + 1) with | none => [] | some p => p
      let nxt := addTermToPoly m c cur
      let b' := if nxt.isEmpty then trieSet bp.buckets (v + 1) none
                else trieSet bp.buckets (v + 1) (some nxt)
      { bp with buckets := b' }


/-- Gate polynomial in `Z[x]/<x_i^2 - x_i>`, with `in0`, `in1` ordered descending. -/
def gatePoly (op : GateOp) (in0 in1 : Nat) : Poly :=
  let (a, b) := if in0 >= in1 then (in0, in1) else (in1, in0)
  let mab := if a == b then [a] else [a, b]
  match op with
  | .buf  => [([in0], (1, 0))]
  | .not  => [([in0], (0, 1)), ([], (1, 0))]
  | .and  => [(mab, (1, 0))]
  | .nand => [(mab, (0, 1)), ([], (1, 0))]
  | .xor  => if a == b then [] else [(mab, (0, 2)), ([a], (1, 0)), ([b], (1, 0))]
  | .xnor => if a == b then [([], (1, 0))] else [(mab, (2, 0)), ([a], (0, 1)), ([b], (0, 1)), ([], (1, 0))]
  | .or   => if a == b then [([a], (1, 0))] else [(mab, (0, 1)), ([a], (1, 0)), ([b], (1, 0))]
  | .nor  => if a == b then [([a], (0, 1)), ([], (1, 0))] else [(mab, (1, 0)), ([a], (0, 1)), ([b], (0, 1)), ([], (1, 0))]

/-- Strip `v` from the head of a monomial `m` (since `v` is the `maxVar` of its bucket). -/
def stripHead (v : Nat) : Monom → Option Monom
  | x :: xs => if x == v then some xs else none
  | [] => none

/-- Multiply `q` (already stripped of `v`) by `gPoly` and insert into `bp`. -/
def insertMul (bp : BucketPoly) (q : Monom) (cq : Coeff) : Poly → BucketPoly
  | [] => bp
  | (mg, cg) :: rest =>
    let bp' := bpAddTerm bp (mergeMonom q mg) (cMul cq cg)
    insertMul bp' q cq rest

def applyGateToBucket (bp : BucketPoly) (v : Nat) (gPoly : Poly) : Poly → Option BucketPoly
  | [] => some bp
  | (m, c) :: rest =>
    match stripHead v m with
    | none => none
    | some q =>
      let bp' := insertMul bp q c gPoly
      applyGateToBucket bp' v gPoly rest

def peelSingleStep (bp : BucketPoly) (g : Gate) : Option BucketPoly :=
  if !(g.in0 < g.out && g.in1 < g.out) then none
  else
    match trieGet bp.buckets (g.out + 1) with
    | none => some bp
    | some p =>
      let bpCleared := { bp with buckets := trieSet bp.buckets (g.out + 1) none }
      applyGateToBucket bpCleared g.out (gatePoly g.op g.in0 g.in1) p

/-- Peel a list of gates (ordered in reverse topological order: outputs -> inputs). -/
def peelGates (bp : BucketPoly) : List Gate → Option BucketPoly
  | [] => some bp
  | g :: gs =>
    match peelSingleStep bp g with
    | none => none
    | some bp' => peelGates bp' gs

def trieIsZero : Trie Poly → Bool
  | .empty => true
  | .node v l r => v.isNone && trieIsZero l && trieIsZero r

def bpIsZero (bp : BucketPoly) : Bool :=
  cIsZero bp.constAcc && trieIsZero bp.buckets

def initAddZ (bp : BucketPoly) (k : Nat) : List Nat → BucketPoly
  | [] => bp
  | z :: zs => initAddZ (bpAddTerm bp [z] (2 ^ k, 0)) (k + 1) zs

def initAddB (bp : BucketPoly) (ai i j : Nat) : List Nat → BucketPoly
  | [] => bp
  | bj :: bs =>
    let m := if ai == bj then [ai] else if ai > bj then [ai, bj] else [bj, ai]
    initAddB (bpAddTerm bp m (0, 2 ^ (i + j))) ai i (j + 1) bs

def initAddA (bBits : List Nat) (bp : BucketPoly) (i : Nat) : List Nat → BucketPoly
  | [] => bp
  | ai :: as => initAddA bBits (initAddB bp ai i 0 bBits) (i + 1) as

/-- Build initial `BucketPoly` for `sum_{k} z_k * 2^k - (sum_i a_i * 2^i) * (sum_j b_j * 2^j)`. -/
def initMulSpec (aBits bBits zBits : List Nat) : BucketPoly :=
  initAddA bBits (initAddZ bpEmpty 0 zBits) 0 aBits

/-- Top-level computable kernel verifier for exact widening multiplier netlists. -/
def verifyMulExact (gatesRev : List Gate) (aBits bBits zBits : List Nat) : Bool :=
  match peelGates (initMulSpec aBits bBits zBits) gatesRev with
  | none => false
  | some bp => bpIsZero bp

/-- Macro-compressed gate step for `O(1)` linear carry-save elimination in Lean's kernel. -/
inductive MacroStep where
  | gate (g : Gate)
  | ha (c s x y : Nat)
  | fa (cout c2 c1 s t1 x y cin : Nat)
  deriving Repr, BEq

def macrosMatch : List MacroStep → List Gate → Bool
  | [], [] => true
  | .gate g :: ms, g' :: gs => decide (g = g') && macrosMatch ms gs
  | .ha c s x y :: ms, g0 :: g1 :: gs =>
    decide (g0 = ⟨.and, c, x, y⟩) && decide (g1 = ⟨.xor, s, x, y⟩) && macrosMatch ms gs
  | .fa cout c2 c1 s t1 x y cin :: ms, g0 :: g1 :: g2 :: g3 :: g4 :: gs =>
    decide (g0 = ⟨.or, cout, c1, c2⟩) && decide (g1 = ⟨.and, c2, t1, cin⟩) &&
    decide (g2 = ⟨.and, c1, x, y⟩) && decide (g3 = ⟨.xor, s, t1, cin⟩) &&
    decide (g4 = ⟨.xor, t1, x, y⟩) && macrosMatch ms gs
  | _, _ => false

def peelMacros (bp : BucketPoly) : List MacroStep → Option BucketPoly
  | [] => some bp
  | .gate g :: ms =>
    match peelSingleStep bp g with
    | none => none
    | some bp' => peelMacros bp' ms
  | .ha c s x y :: ms =>
    if c != s && c < 1048575 && s < 1048575 then
      match trieGet bp.buckets (c + 1), trieGet bp.buckets (s + 1) with
      | some [([mC], cC)], some [([mS], cS)] =>
        if mC == c && mS == s && cIsZero (cAdd cC (cMul (0, 2) cS)) then
          let b1 := trieSet bp.buckets (c + 1) none
          let b2 := trieSet b1 (s + 1) none
          let bp1 := bpAddTerm { bp with buckets := b2 } [x] cS
          let bp2 := bpAddTerm bp1 [y] cS
          peelMacros bp2 ms
        else none
      | _, _ => none
    else none
  | .fa cout _ _ s _ x y cin :: ms =>
    if cout != s && cout < 1048575 && s < 1048575 then
      match trieGet bp.buckets (cout + 1), trieGet bp.buckets (s + 1) with
      | some [([mCout], cCout)], some [([mS], cS)] =>
        if mCout == cout && mS == s && cIsZero (cAdd cCout (cMul (0, 2) cS)) then
          let b1 := trieSet bp.buckets (cout + 1) none
          let b2 := trieSet b1 (s + 1) none
          let bp1 := bpAddTerm { bp with buckets := b2 } [x] cS
          let bp2 := bpAddTerm bp1 [y] cS
          let bp3 := bpAddTerm bp2 [cin] cS
          peelMacros bp3 ms
        else none
      | _, _ => none
    else none

def verifyMulMacro (macros : List MacroStep) (gatesRev : List Gate)
    (aBits bBits zBits : List Nat) : Bool :=
  if !macrosMatch macros gatesRev then false
  else
    match peelMacros (initMulSpec aBits bBits zBits) macros with
    | none => false
    | some bp => bpIsZero bp

end FoldLean.BitVec
