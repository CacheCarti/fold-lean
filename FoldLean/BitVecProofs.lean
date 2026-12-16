import FoldLean.BitVec

namespace FoldLean.BitVec

/-- Evaluate a gate on `{0, 1} : Int` signals. -/
def evalGate (op : GateOp) (a b : Int) : Int :=
  match op with
  | .buf  => a
  | .not  => 1 - a
  | .and  => a * b
  | .nand => 1 - a * b
  | .xor  => a + b - 2 * a * b
  | .xnor => 1 - a - b + 2 * a * b
  | .or   => a + b - a * b
  | .nor  => 1 - a - b + a * b

def evalBits (env : Nat → Int) (bits : List Nat) : Int :=
  match bits with
  | [] => 0
  | b :: bs => env b + 2 * evalBits env bs

def ValidEnv (env : Nat → Int) : Prop :=
  ∀ v, env v = 0 ∨ env v = 1

def GatesHold (env : Nat → Int) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, env g.out = evalGate g.op (env g.in0) (env g.in1)

def evalMonom (env : Nat → Int) : Monom → Int
  | [] => 1
  | v :: vs => env v * evalMonom env vs

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (m, c) :: rest => cToInt c * evalMonom env m + evalPoly env rest

def evalTrie (env : Nat → Int) : Trie Poly → Int
  | .empty => 0
  | .node v l r =>
    let vc := match v with | none => 0 | some p => evalPoly env p
    vc + evalTrie env l + evalTrie env r

def evalBP (env : Nat → Int) (bp : BucketPoly) : Int :=
  cToInt bp.constAcc + evalTrie env bp.buckets

/-! ### Arithmetic & Monomial Lemmas -/

theorem cToInt_cNorm (c : Coeff) : cToInt (cNorm c) = cToInt c := by
  unfold cNorm cToInt
  split <;> omega

theorem cToInt_cAdd (a b : Coeff) : cToInt (cAdd a b) = cToInt a + cToInt b := by
  unfold cAdd
  rw [cToInt_cNorm]
  unfold cToInt
  omega

theorem cToInt_cMul (a b : Coeff) : cToInt (cMul a b) = cToInt a * cToInt b := by
  unfold cMul
  split
  · next h =>
    rcases Bool.or_eq_true _ _ |>.mp h with ha | hb
    · have : a.1 = a.2 := Nat.beq_eq_true_eq _ _ |>.mp ha
      simp [cToInt, this]
    · have : b.1 = b.2 := Nat.beq_eq_true_eq _ _ |>.mp hb
      simp [cToInt, this]
  · rw [cToInt_cNorm]
    unfold cToInt
    have h1 : ((a.1 * b.1 + a.2 * b.2 : Nat) : Int) - ((a.1 * b.2 + a.2 * b.1 : Nat) : Int) =
        ((a.1 : Int) - (a.2 : Int)) * ((b.1 : Int) - (b.2 : Int)) := by
      push_cast
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    exact h1

theorem cIsZero_iff (c : Coeff) : cIsZero c = true ↔ cToInt c = 0 := by
  unfold cIsZero cToInt
  constructor
  · intro h
    have : c.1 = c.2 := Nat.beq_eq_true_eq _ _ |>.mp h
    rw [this]; omega
  · intro h
    have : c.1 = c.2 := by omega
    exact Nat.beq_eq_true_eq _ _ |>.mpr this

theorem env_sq (hEnv : ValidEnv env) (v : Nat) : env v * env v = env v := by
  rcases hEnv v with h | h <;> simp [h]

theorem evalMonom_mergeMonomFuel (hEnv : ValidEnv env) :
    ∀ k m1 m2, m1.length + m2.length < k →
      evalMonom env (mergeMonomFuel k m1 m2) = evalMonom env m1 * evalMonom env m2
  | 0, _, _, hk => by omega
  | _ + 1, [], bs, _ => by simp [mergeMonomFuel, evalMonom]
  | _ + 1, a :: as, [], _ => by simp [mergeMonomFuel, evalMonom]
  | k + 1, a :: as, b :: bs, hk => by
    simp only [mergeMonomFuel]
    split
    · next h =>
      have hab : a = b := Nat.beq_eq_true_eq _ _ |>.mp h
      subst hab
      simp only [evalMonom]
      rw [evalMonom_mergeMonomFuel hEnv k as bs (by simp only [List.length_cons] at hk; omega)]
      calc env a * (evalMonom env as * evalMonom env bs)
        _ = env a * evalMonom env as * evalMonom env bs := by rw [Int.mul_assoc]
        _ = (env a * env a) * evalMonom env as * evalMonom env bs := by rw [env_sq hEnv a]
        _ = (env a * evalMonom env as) * (env a * evalMonom env bs) := by
            simp only [Int.mul_assoc]; rw [Int.mul_left_comm (env a) (evalMonom env as)]
    · split
      · simp only [evalMonom]
        rw [evalMonom_mergeMonomFuel hEnv k as (b :: bs) (by simp only [List.length_cons] at hk ⊢; omega)]
        simp only [evalMonom, Int.mul_assoc]
      · simp only [evalMonom]
        rw [evalMonom_mergeMonomFuel hEnv k (a :: as) bs (by simp only [List.length_cons] at hk ⊢; omega)]
        simp only [evalMonom]
        rw [Int.mul_left_comm (env b) (env a * evalMonom env as) (evalMonom env bs)]

theorem evalMonom_mergeMonom (hEnv : ValidEnv env) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 :=
  evalMonom_mergeMonomFuel hEnv (m1.length + m2.length + 1) m1 m2 (by omega)

theorem evalPoly_addTermToPoly (env : Nat → Int) (m : Monom) (c : Coeff) :
    ∀ p : Poly, evalPoly env (addTermToPoly m c p) = cToInt c * evalMonom env m + evalPoly env p
  | [] => by
    simp only [addTermToPoly]
    split
    · next h =>
      have hc := (cIsZero_iff c).mp h
      simp [evalPoly, hc]
    · simp [evalPoly]
  | (m0, c0) :: rest => by
    simp only [addTermToPoly]
    split
    · next h =>
      have hm : m = m0 := beq_iff_eq.mp h
      subst hm
      split
      · next hz =>
        have hcz : cToInt (cAdd c0 c) = 0 := (cIsZero_iff _).mp hz
        rw [cToInt_cAdd] at hcz
        simp only [evalPoly]
        have hmul : (cToInt c0 + cToInt c) * evalMonom env m = 0 := by rw [hcz, Int.zero_mul]
        rw [Int.add_mul] at hmul
        omega
      · simp only [evalPoly, cToInt_cAdd, Int.add_mul]
        omega
    · split
      · split
        · next hz =>
          have hc := (cIsZero_iff c).mp hz
          simp [evalPoly, hc]
        · simp only [evalPoly]
      · simp only [evalPoly]
        rw [evalPoly_addTermToPoly env m c rest]
        omega

def optPolyEval (env : Nat → Int) : Option Poly → Int
  | none => 0
  | some p => evalPoly env p

theorem evalTrie_trieSetAux (env : Nat → Int) :
    ∀ d (t : Trie Poly) (n : Nat) (val : Option Poly),
      evalTrie env (trieSetAux d t n val) =
        evalTrie env t - optPolyEval env (trieGetAux d t n) + optPolyEval env val
  | 0, .empty, _, val => by simp [trieSetAux, trieGetAux, evalTrie, optPolyEval]
  | 0, .node v l r, _, val => by
    simp [trieSetAux, trieGetAux, evalTrie, optPolyEval]
    cases v <;> simp <;> omega
  | d + 1, .empty, n, val => by
    simp only [trieSetAux, trieGetAux, evalTrie, optPolyEval]
    split
    · simp [evalTrie]
    · split
      · simp only [evalTrie]
        rw [evalTrie_trieSetAux env d .empty (n / 2) val]
        simp [trieGetAux, evalTrie, optPolyEval]
      · simp only [evalTrie]
        rw [evalTrie_trieSetAux env d .empty (n / 2) val]
        simp [trieGetAux, evalTrie, optPolyEval]
  | d + 1, .node v l r, n, val => by
    simp only [trieSetAux, trieGetAux]
    split
    · simp [evalTrie, optPolyEval]
      cases v <;> simp <;> omega
    · split
      · simp only [evalTrie]
        rw [evalTrie_trieSetAux env d l (n / 2) val]
        cases v <;> simp <;> omega
      · simp only [evalTrie]
        rw [evalTrie_trieSetAux env d r (n / 2) val]
        cases v <;> simp <;> omega

theorem evalBP_bpAddTerm (env : Nat → Int) (bp : BucketPoly) (m : Monom) (c : Coeff) :
    evalBP env (bpAddTerm bp m c) = evalBP env bp + cToInt c * evalMonom env m := by
  unfold bpAddTerm
  split
  · next hz =>
    have hc := (cIsZero_iff c).mp hz
    simp [hc]
  · cases m with
    | nil =>
      simp only [evalBP, evalMonom, cToInt_cAdd]
      omega
    | cons v vs =>
      simp only [evalBP]
      have hset := evalTrie_trieSetAux env 20 bp.buckets (v + 1)
      cases hget : trieGetAux 20 bp.buckets (v + 1) with
      | none =>
        have hpoly := evalPoly_addTermToPoly env (v :: vs) c []
        simp only [evalPoly, Int.add_zero] at hpoly
        simp only [trieGet, hget]
        split
        · next hemp =>
          have hnil : addTermToPoly (v :: vs) c [] = [] := List.isEmpty_iff.mp hemp
          rw [hnil, evalPoly] at hpoly
          change cToInt bp.constAcc + evalTrie env (trieSetAux 20 bp.buckets (v + 1) none) = _
          rw [hset none, hget]
          simp only [optPolyEval]
          omega
        · change cToInt bp.constAcc + evalTrie env (trieSetAux 20 bp.buckets (v + 1) (some (addTermToPoly (v :: vs) c []))) = _
          rw [hset (some (addTermToPoly (v :: vs) c [])), hget]
          simp only [optPolyEval]
          omega
      | some p =>
        have hpoly := evalPoly_addTermToPoly env (v :: vs) c p
        simp only [trieGet, hget]
        split
        · next hemp =>
          have hnil : addTermToPoly (v :: vs) c p = [] := List.isEmpty_iff.mp hemp
          rw [hnil, evalPoly] at hpoly
          change cToInt bp.constAcc + evalTrie env (trieSetAux 20 bp.buckets (v + 1) none) = _
          rw [hset none, hget]
          simp only [optPolyEval]
          omega
        · change cToInt bp.constAcc + evalTrie env (trieSetAux 20 bp.buckets (v + 1) (some (addTermToPoly (v :: vs) c p))) = _
          rw [hset (some (addTermToPoly (v :: vs) c p)), hget]
          simp only [optPolyEval]
          omega

theorem evalPoly_gatePoly (hEnv : ValidEnv env) (op : GateOp) (in0 in1 : Nat) :
    evalPoly env (gatePoly op in0 in1) = evalGate op (env in0) (env in1) := by
  unfold gatePoly evalGate
  by_cases hle : in0 ≥ in1
  · simp only [hle, ↓reduceIte]
    by_cases heq : in0 = in1
    · subst heq
      rcases hEnv in0 with h0 | h0 <;> cases op <;> simp [evalPoly, evalMonom, cToInt, h0] <;> omega
    · have hbeq : (in0 == in1) = false := beq_false_of_ne heq
      simp only [hbeq]
      cases op <;> simp [evalPoly, evalMonom, cToInt, Int.mul_assoc] <;> omega
  · simp only [hle, ↓reduceIte]
    have hne : in1 ≠ in0 := by omega
    have hbeq : (in1 == in0) = false := beq_false_of_ne hne
    simp only [hbeq]
    cases op <;> simp [evalPoly, evalMonom, cToInt, Int.mul_assoc, Int.mul_comm (env in1) (env in0)] <;> omega

theorem evalBP_insertMul (hEnv : ValidEnv env) (bp : BucketPoly) (q : Monom) (cq : Coeff) :
    ∀ gp : Poly,
      evalBP env (insertMul bp q cq gp) =
        evalBP env bp + cToInt cq * evalMonom env q * evalPoly env gp
  | [] => by simp [insertMul, evalPoly]
  | (mg, cg) :: rest => by
    simp only [insertMul, evalPoly]
    rw [evalBP_insertMul hEnv _ q cq rest]
    rw [evalBP_bpAddTerm, cToInt_cMul, evalMonom_mergeMonom hEnv q mg]
    have h1 : cToInt cq * cToInt cg * (evalMonom env q * evalMonom env mg) =
        cToInt cq * evalMonom env q * (cToInt cg * evalMonom env mg) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (cToInt cg)]
    rw [Int.mul_add]
    omega

theorem evalBP_applyGateToBucket (hEnv : ValidEnv env) (v : Nat) (gPoly : Poly)
    (hg : evalPoly env gPoly = env v) :
    ∀ bp p bp', applyGateToBucket bp v gPoly p = some bp' →
      evalBP env bp' = evalBP env bp + evalPoly env p
  | bp, [], bp', h => by
    simp only [applyGateToBucket, Option.some.injEq] at h
    subst h
    simp [evalPoly]
  | bp, (m, c) :: rest, bp', h => by
    simp only [applyGateToBucket] at h
    cases hst : stripHead v m with
    | none => simp [hst] at h
    | some q =>
      simp only [hst] at h
      have hm : evalMonom env m = env v * evalMonom env q := by
        cases m with
        | nil => simp [stripHead] at hst
        | cons x xs =>
          simp only [stripHead] at hst
          split at hst
          · next hxv =>
            have hx : x = v := Nat.beq_eq_true_eq _ _ |>.mp hxv
            cases hst
            simp [evalMonom, hx]
          · simp at hst
      have ih := evalBP_applyGateToBucket hEnv v gPoly hg
        (insertMul bp q c gPoly) rest bp' h
      rw [ih, evalBP_insertMul hEnv, hg, evalPoly, hm]
      have hmul : cToInt c * evalMonom env q * env v = cToInt c * (env v * evalMonom env q) := by
        rw [Int.mul_assoc, Int.mul_comm (evalMonom env q) (env v)]
      omega

theorem evalBP_peelSingleStep (hEnv : ValidEnv env) (bp : BucketPoly) (g : Gate) (bp1 : BucketPoly)
    (hg : env g.out = evalGate g.op (env g.in0) (env g.in1))
    (h : peelSingleStep bp g = some bp1) :
    evalBP env bp1 = evalBP env bp := by
  unfold peelSingleStep at h
  split at h
  · simp at h
  · cases hget : trieGetAux 20 bp.buckets (g.out + 1) with
    | none =>
      simp only [trieGet, hget, Option.some.injEq] at h
      subst h; rfl
    | some p =>
      simp only [trieGet, hget] at h
      have hgPoly : evalPoly env (gatePoly g.op g.in0 g.in1) = env g.out := by
        rw [evalPoly_gatePoly hEnv, ← hg]
      have h1 := evalBP_applyGateToBucket hEnv g.out (gatePoly g.op g.in0 g.in1) hgPoly
        { bp with buckets := trieSet bp.buckets (g.out + 1) none } p bp1 h
      rw [h1]
      simp only [evalBP]
      rw [show trieSet bp.buckets (g.out + 1) none = trieSetAux 20 bp.buckets (g.out + 1) none from rfl]
      rw [evalTrie_trieSetAux, hget]
      simp only [optPolyEval]
      omega

theorem fa_linear_id (hEnv : ValidEnv env) (x y cin : Nat) :
    2 * evalGate .or (evalGate .and (env x) (env y))
          (evalGate .and (evalGate .xor (env x) (env y)) (env cin)) +
        evalGate .xor (evalGate .xor (env x) (env y)) (env cin) =
      env x + env y + env cin := by
  rcases hEnv x with hx | hx <;> rcases hEnv y with hy | hy <;> rcases hEnv cin with hc | hc <;>
    simp [evalGate, hx, hy, hc]

theorem ha_linear_id (hEnv : ValidEnv env) (x y : Nat) :
    2 * evalGate .and (env x) (env y) + evalGate .xor (env x) (env y) = env x + env y := by
  rcases hEnv x with hx | hx <;> rcases hEnv y with hy | hy <;> simp [evalGate, hx, hy]

theorem trieGet_trieSet_ne (d : Nat) (t : Trie Poly) (k1 k2 : Nat) (val : Option Poly)
    (hk1 : k1 < 2 ^ d) (hk2 : k2 < 2 ^ d) (hne : k1 ≠ k2) :
    trieGetAux d (trieSetAux d t k1 val) k2 = trieGetAux d t k2 := by
  induction d generalizing t k1 k2 with
  | zero =>
    exfalso
    simp only [Nat.pow_zero] at hk1 hk2
    omega
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    cases t with
    | empty =>
      simp only [trieSetAux, trieGetAux]
      split
      · next h1 =>
        have h1' : k1 = 0 := Nat.beq_eq_true_eq _ _ |>.mp h1
        have h2' : k2 ≠ 0 := by omega
        simp [trieGetAux, beq_false_of_ne h2']
      · split
        · simp only [trieGetAux]
          split
          · rfl
          · split
            · next hk2_even =>
              rw [ih .empty (k1 / 2) (k2 / 2) (by omega) (by omega) (by
                have : k1 % 2 = 0 := Nat.beq_eq_true_eq _ _ |>.mp ‹_›
                have : k2 % 2 = 0 := Nat.beq_eq_true_eq _ _ |>.mp hk2_even
                omega)]
              simp [trieGetAux]
            · simp
        · simp only [trieGetAux]
          split
          · rfl
          · split
            · simp
            · next hk2_odd =>
              rw [ih .empty (k1 / 2) (k2 / 2) (by omega) (by omega) (by
                have h1m : k1 % 2 = 1 := by
                  have hne0 : k1 % 2 ≠ 0 := fun hm => by simp [hm] at ‹¬(k1 % 2 == 0) = true›
                  omega
                have h2m : k2 % 2 = 1 := by
                  have hne0 : k2 % 2 ≠ 0 := fun hm => by simp [hm] at hk2_odd
                  omega
                omega)]
              simp [trieGetAux]
    | node v l r =>
      simp only [trieSetAux, trieGetAux]
      split
      · next h1 =>
        have h1' : k1 = 0 := Nat.beq_eq_true_eq _ _ |>.mp h1
        have h2' : k2 ≠ 0 := by omega
        simp [trieGetAux, beq_false_of_ne h2']
      · split
        · simp only [trieGetAux]
          split
          · rfl
          · split
            · next hk2_even =>
              exact ih l (k1 / 2) (k2 / 2) (by omega) (by omega) (by
                have : k1 % 2 = 0 := Nat.beq_eq_true_eq _ _ |>.mp ‹_›
                have : k2 % 2 = 0 := Nat.beq_eq_true_eq _ _ |>.mp hk2_even
                omega)
            · rfl
        · simp only [trieGetAux]
          split
          · rfl
          · split
            · rfl
            · next hk2_odd =>
              exact ih r (k1 / 2) (k2 / 2) (by omega) (by omega) (by
                have h1m : k1 % 2 = 1 := by
                  have hne0 : k1 % 2 ≠ 0 := fun hm => by simp [hm] at ‹¬(k1 % 2 == 0) = true›
                  omega
                have h2m : k2 % 2 = 1 := by
                  have hne0 : k2 % 2 ≠ 0 := fun hm => by simp [hm] at hk2_odd
                  omega
                omega)

theorem evalBP_fa_step (_hEnv : ValidEnv env) (bp : BucketPoly)
    (cout s x y cin : Nat) (cCout cS : Coeff)
    (hBound1 : cout + 1 < 2 ^ 20) (hBound2 : s + 1 < 2 ^ 20) (hne : cout ≠ s)
    (hCout : trieGetAux 20 bp.buckets (cout + 1) = some [([cout], cCout)])
    (hS : trieGetAux 20 bp.buckets (s + 1) = some [([s], cS)])
    (hZero : cIsZero (cAdd cCout (cMul (0, 2) cS)) = true)
    (hFA : 2 * env cout + env s = env x + env y + env cin) :
    evalBP env (bpAddTerm (bpAddTerm (bpAddTerm
      { bp with buckets := trieSet (trieSet bp.buckets (cout + 1) none) (s + 1) none }
      [x] cS) [y] cS) [cin] cS) = evalBP env bp := by
  have hcz : cToInt cCout + (0 - 2) * cToInt cS = 0 := by
    have hz := (cIsZero_iff _).mp hZero
    rw [cToInt_cAdd, cToInt_cMul] at hz
    simpa [cToInt] using hz
  have hc2Eq : cToInt cCout = 2 * cToInt cS := by omega
  rw [evalBP_bpAddTerm, evalBP_bpAddTerm, evalBP_bpAddTerm]
  simp only [evalBP, evalMonom, Int.mul_one]
  rw [show trieSet (trieSet bp.buckets (cout + 1) none) (s + 1) none =
      trieSetAux 20 (trieSetAux 20 bp.buckets (cout + 1) none) (s + 1) none from rfl]
  rw [evalTrie_trieSetAux, trieGet_trieSet_ne 20 bp.buckets (cout + 1) (s + 1) none hBound1 hBound2 (by omega)]
  rw [evalTrie_trieSetAux, hCout, hS]
  simp only [optPolyEval, evalPoly, evalMonom, Int.mul_one, Int.add_zero]
  have hLin : cToInt cS * (env x + env y + env cin) =
      cToInt cCout * env cout + cToInt cS * env s := by
    rw [← hFA, hc2Eq, Int.mul_add, Int.mul_assoc, Int.mul_left_comm (cToInt cS) 2 (env cout)]
  rw [Int.mul_add, Int.mul_add] at hLin
  omega

theorem evalBP_ha_step (_hEnv : ValidEnv env) (bp : BucketPoly)
    (c s x y : Nat) (cC cS : Coeff)
    (hBound1 : c + 1 < 2 ^ 20) (hBound2 : s + 1 < 2 ^ 20) (hne : c ≠ s)
    (hC_get : trieGetAux 20 bp.buckets (c + 1) = some [([c], cC)])
    (hS_get : trieGetAux 20 bp.buckets (s + 1) = some [([s], cS)])
    (hZero : cIsZero (cAdd cC (cMul (0, 2) cS)) = true)
    (hHA : 2 * env c + env s = env x + env y) :
    evalBP env (bpAddTerm (bpAddTerm
      { bp with buckets := trieSet (trieSet bp.buckets (c + 1) none) (s + 1) none }
      [x] cS) [y] cS) = evalBP env bp := by
  have hcz : cToInt cC + (0 - 2) * cToInt cS = 0 := by
    have hz := (cIsZero_iff _).mp hZero
    rw [cToInt_cAdd, cToInt_cMul] at hz
    simpa [cToInt] using hz
  have hc2Eq : cToInt cC = 2 * cToInt cS := by omega
  rw [evalBP_bpAddTerm, evalBP_bpAddTerm]
  simp only [evalBP, evalMonom, Int.mul_one]
  rw [show trieSet (trieSet bp.buckets (c + 1) none) (s + 1) none =
      trieSetAux 20 (trieSetAux 20 bp.buckets (c + 1) none) (s + 1) none from rfl]
  rw [evalTrie_trieSetAux, trieGet_trieSet_ne 20 bp.buckets (c + 1) (s + 1) none hBound1 hBound2 (by omega)]
  rw [evalTrie_trieSetAux, hC_get, hS_get]
  simp only [optPolyEval, evalPoly, evalMonom, Int.mul_one, Int.add_zero]
  have hLin : cToInt cS * (env x + env y) =
      cToInt cC * env c + cToInt cS * env s := by
    rw [← hHA, hc2Eq, Int.mul_add, Int.mul_assoc, Int.mul_left_comm (cToInt cS) 2 (env c)]
  rw [Int.mul_add] at hLin
  omega

theorem evalBP_peelGates (hEnv : ValidEnv env) :
    ∀ gs bp bp', GatesHold env gs → peelGates bp gs = some bp' →
      evalBP env bp' = evalBP env bp
  | [], bp, bp', _, h => by
    simp only [peelGates, Option.some.injEq] at h
    subst h; rfl
  | g :: gs, bp, bp', hGates, h => by
    simp only [peelGates] at h
    cases hs : peelSingleStep bp g with
    | none => simp [hs] at h
    | some bp1 =>
      simp only [hs] at h
      have hg : env g.out = evalGate g.op (env g.in0) (env g.in1) := hGates g List.mem_cons_self
      have h1 := evalBP_peelSingleStep hEnv bp g bp1 hg hs
      have h2 := evalBP_peelGates hEnv gs bp1 bp'
        (fun g' hg' => hGates g' (List.mem_cons_of_mem _ hg')) h
      rw [h2, h1]

theorem evalTrie_trieIsZero (env : Nat → Int) :
    ∀ t : Trie Poly, trieIsZero t = true → evalTrie env t = 0
  | .empty, _ => rfl
  | .node v l r, h => by
    simp only [trieIsZero, Bool.and_eq_true] at h
    rcases h with ⟨⟨hv, hl⟩, hr⟩
    have hv' : v = none := Option.isNone_iff_eq_none.mp hv
    subst hv'
    simp only [evalTrie]
    rw [evalTrie_trieIsZero env l hl, evalTrie_trieIsZero env r hr]
    omega

theorem evalBP_bpIsZero (env : Nat → Int) (bp : BucketPoly) (h : bpIsZero bp = true) :
    evalBP env bp = 0 := by
  simp only [bpIsZero, Bool.and_eq_true] at h
  rcases h with ⟨hc, ht⟩
  have hc0 : cToInt bp.constAcc = 0 := (cIsZero_iff _).mp hc
  simp only [evalBP, hc0, evalTrie_trieIsZero env bp.buckets ht, Int.add_zero]

theorem evalBP_initAddZ (env : Nat → Int) :
    ∀ k zs bp, evalBP env (initAddZ bp k zs) = evalBP env bp + (2 ^ k : Int) * evalBits env zs
  | _, [], bp => by simp [initAddZ, evalBits]
  | k, z :: zs, bp => by
    simp only [initAddZ, evalBits]
    rw [evalBP_initAddZ env (k + 1) zs, evalBP_bpAddTerm]
    simp only [cToInt, evalMonom, Int.mul_one, Int.ofNat_zero, Int.sub_zero]
    have hpow : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [Int.mul_add, hpow]
    have h1 : (2 * (2 ^ k : Int)) * evalBits env zs = (2 ^ k : Int) * (2 * evalBits env zs) := by
      rw [Int.mul_comm 2 (2 ^ k : Int), Int.mul_assoc]
    push_cast
    omega

theorem evalBP_initAddB (hEnv : ValidEnv env) (ai i : Nat) :
    ∀ j bs bp, evalBP env (initAddB bp ai i j bs) =
      evalBP env bp - (2 ^ (i + j) : Int) * env ai * evalBits env bs
  | _, [], bp => by simp [initAddB, evalBits]
  | j, bj :: bs, bp => by
    simp only [initAddB, evalBits]
    rw [evalBP_initAddB hEnv ai i (j + 1) bs, evalBP_bpAddTerm]
    have hm : evalMonom env (if ai == bj then [ai] else if ai > bj then [ai, bj] else [bj, ai]) =
        env ai * env bj := by
      split
      · next h =>
        have heq : ai = bj := Nat.beq_eq_true_eq _ _ |>.mp h
        subst heq; simp [evalMonom, env_sq hEnv ai]
      · split
        · simp [evalMonom]
        · simp [evalMonom, Int.mul_comm]
    rw [hm]
    simp only [cToInt, Int.ofNat_zero, Int.zero_sub, Int.neg_mul, Int.mul_assoc]
    have hpow : (2 ^ (i + (j + 1)) : Int) = 2 * (2 ^ (i + j) : Int) := by
      rw [show i + (j + 1) = (i + j) + 1 by omega, Int.pow_succ, Int.mul_comm]
    rw [hpow, Int.mul_add]
    have h1 : (2 * (2 ^ (i + j) : Int)) * env ai * evalBits env bs =
        (2 ^ (i + j) : Int) * env ai * (2 * evalBits env bs) := by
      rw [Int.mul_comm 2 (2 ^ (i + j) : Int)]
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (env ai) 2 (evalBits env bs)]
    push_cast
    rw [Int.mul_add (2 ^ (i + j) : Int) (env ai * env bj) (env ai * (2 * evalBits env bs))]
    rw [← Int.mul_assoc (2 ^ (i + j) : Int) (env ai) (2 * evalBits env bs), ← h1]
    rw [Int.mul_assoc (2 * (2 ^ (i + j) : Int)) (env ai) (evalBits env bs)]
    omega

theorem evalBP_initAddA (hEnv : ValidEnv env) (bBits : List Nat) :
    ∀ i as bp, evalBP env (initAddA bBits bp i as) =
      evalBP env bp - (2 ^ i : Int) * evalBits env as * evalBits env bBits
  | _, [], bp => by simp [initAddA, evalBits]
  | i, ai :: as, bp => by
    simp only [initAddA, evalBits]
    rw [evalBP_initAddA hEnv bBits (i + 1) as, evalBP_initAddB hEnv ai i 0 bBits]
    simp only [Nat.add_zero]
    have hpow : (2 ^ (i + 1) : Int) = 2 * (2 ^ i : Int) := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow]
    have h1 : (2 * (2 ^ i : Int)) * evalBits env as * evalBits env bBits =
        (2 ^ i : Int) * (2 * evalBits env as) * evalBits env bBits := by
      rw [Int.mul_comm 2 (2 ^ i : Int)]
      simp only [Int.mul_assoc]
    rw [h1, Int.mul_add (2 ^ i : Int), Int.add_mul]
    omega

theorem evalBP_initMulSpec (hEnv : ValidEnv env) (aBits bBits zBits : List Nat) :
    evalBP env (initMulSpec aBits bBits zBits) =
      evalBits env zBits - evalBits env aBits * evalBits env bBits := by
  unfold initMulSpec
  rw [evalBP_initAddA hEnv bBits 0 aBits, evalBP_initAddZ]
  simp [evalBP, bpEmpty, cToInt, evalTrie]

/-- Zero-trust soundness theorem for FOLD hardware multiplier DAG verification. -/
theorem verifyMulExact_sound (env : Nat → Int)
    (hEnv : ValidEnv env)
    (gatesRev : List Gate) (aBits bBits zBits : List Nat)
    (hGates : GatesHold env gatesRev)
    (hVer : verifyMulExact gatesRev aBits bBits zBits = true) :
    evalBits env zBits = evalBits env aBits * evalBits env bBits := by
  unfold verifyMulExact at hVer
  cases hpeel : peelGates (initMulSpec aBits bBits zBits) gatesRev with
  | none => simp [hpeel] at hVer
  | some bp =>
    simp only [hpeel] at hVer
    have h0 := evalBP_bpIsZero env bp hVer
    have h1 := evalBP_peelGates hEnv gatesRev (initMulSpec aBits bBits zBits) bp hGates hpeel
    have h2 := evalBP_initMulSpec hEnv aBits bBits zBits
    omega

theorem evalBP_peelMacros (hEnv : ValidEnv env) :
    ∀ ms gs bp bp', macrosMatch ms gs = true → GatesHold env gs → peelMacros bp ms = some bp' →
      evalBP env bp' = evalBP env bp
  | [], [], bp, bp', _, _, h => by
    simp only [peelMacros, Option.some.injEq] at h
    subst h; rfl
  | [], _ :: _, _, _, hm, _, _ => by simp [macrosMatch] at hm
  | _ :: _, [], _, _, hm, _, _ => by
    cases ‹MacroStep› <;> simp [macrosMatch] at hm
  | .gate g :: ms, g' :: gs, bp, bp', hm, hGates, h => by
    simp only [macrosMatch, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨hgEq, hm'⟩
    subst hgEq
    simp only [peelMacros] at h
    cases hs : peelSingleStep bp g with
    | none => simp [hs] at h
    | some bp1 =>
      simp only [hs] at h
      have hg : env g.out = evalGate g.op (env g.in0) (env g.in1) := hGates g List.mem_cons_self
      have h1 := evalBP_peelSingleStep hEnv bp g bp1 hg hs
      have h2 := evalBP_peelMacros hEnv ms gs bp1 bp' hm'
        (fun g' hg' => hGates g' (List.mem_cons_of_mem _ hg')) h
      rw [h2, h1]
  | .ha c s x y :: ms, g0 :: g1 :: gs, bp, bp', hm, hGates, h => by
    simp only [macrosMatch, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨⟨hg0, hg1⟩, hm'⟩
    subst hg0 hg1
    simp only [peelMacros] at h
    split at h
    · next hCond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨hne, hb1⟩, hb2⟩
      split at h
      · next mC cC mS cS hC_get hS_get =>
        split at h
        · next hC =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hC
          rcases hC with ⟨⟨hmC, hmS⟩, hZero⟩
          subst hmC hmS
          have hG0 : env mC = evalGate .and (env x) (env y) := hGates ⟨.and, mC, x, y⟩ (by simp)
          have hG1 : env mS = evalGate .xor (env x) (env y) := hGates ⟨.xor, mS, x, y⟩ (by simp)
          have hHA : 2 * env mC + env mS = env x + env y := by
            rw [hG0, hG1]; exact ha_linear_id hEnv x y
          have hIH := evalBP_peelMacros hEnv ms gs _ bp' hm'
            (fun g' hg' => hGates g' (by simp [hg'])) h
          rw [hIH, evalBP_ha_step hEnv bp mC mS x y cC cS (by omega) (by omega) hne hC_get hS_get hZero hHA]
        · simp at h
      · simp at h
    · simp at h
  | .ha _ _ _ _ :: _, [_], _, _, hm, _, _ => by simp [macrosMatch] at hm
  | .fa cout c2 c1 s t1 x y cin :: ms, g0 :: g1 :: g2 :: g3 :: g4 :: gs, bp, bp', hm, hGates, h => by
    simp only [macrosMatch, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨⟨⟨⟨⟨hg0, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hm'⟩
    subst hg0 hg1 hg2 hg3 hg4
    simp only [peelMacros] at h
    split at h
    · next hCond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨hne, hb1⟩, hb2⟩
      split at h
      · next mCout cCout mS cS hCout hS =>
        split at h
        · next hC =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hC
          rcases hC with ⟨⟨hmC, hmS⟩, hZero⟩
          subst hmC hmS
          have hG0 : env mCout = evalGate .or (env c1) (env c2) := hGates ⟨.or, mCout, c1, c2⟩ (by simp)
          have hG1 : env c2 = evalGate .and (env t1) (env cin) := hGates ⟨.and, c2, t1, cin⟩ (by simp)
          have hG2 : env c1 = evalGate .and (env x) (env y) := hGates ⟨.and, c1, x, y⟩ (by simp)
          have hG3 : env mS = evalGate .xor (env t1) (env cin) := hGates ⟨.xor, mS, t1, cin⟩ (by simp)
          have hG4 : env t1 = evalGate .xor (env x) (env y) := hGates ⟨.xor, t1, x, y⟩ (by simp)
          have hFA : 2 * env mCout + env mS = env x + env y + env cin := by
            rw [hG0, hG1, hG2, hG3, hG4]; exact fa_linear_id hEnv x y cin
          have hIH := evalBP_peelMacros hEnv ms gs _ bp' hm'
            (fun g' hg' => hGates g' (by simp [hg'])) h
          rw [hIH, evalBP_fa_step hEnv bp mCout mS x y cin cCout cS (by omega) (by omega) hne hCout hS hZero hFA]
        · simp at h
      · simp at h
    · simp at h
  | .fa _ _ _ _ _ _ _ _ :: _, [_], _, _, hm, _, _ => by simp [macrosMatch] at hm
  | .fa _ _ _ _ _ _ _ _ :: _, [_, _], _, _, hm, _, _ => by simp [macrosMatch] at hm
  | .fa _ _ _ _ _ _ _ _ :: _, [_, _, _], _, _, hm, _, _ => by simp [macrosMatch] at hm
  | .fa _ _ _ _ _ _ _ _ :: _, [_, _, _, _], _, _, hm, _, _ => by simp [macrosMatch] at hm

/-- Zero-trust soundness theorem for macro-compressed FOLD hardware multiplier verification. -/
theorem verifyMulMacro_sound (env : Nat → Int)
    (hEnv : ValidEnv env)
    (macros : List MacroStep) (gatesRev : List Gate) (aBits bBits zBits : List Nat)
    (hGates : GatesHold env gatesRev)
    (hVer : verifyMulMacro macros gatesRev aBits bBits zBits = true) :
    evalBits env zBits = evalBits env aBits * evalBits env bBits := by
  unfold verifyMulMacro at hVer
  split at hVer
  · simp at hVer
  · next hMatch =>
    have hm : macrosMatch macros gatesRev = true := by simpa using hMatch
    cases hpeel : peelMacros (initMulSpec aBits bBits zBits) macros with
    | none => simp [hpeel] at hVer
    | some bp =>
      simp only [hpeel] at hVer
      have h0 := evalBP_bpIsZero env bp hVer
      have h1 := evalBP_peelMacros hEnv macros gatesRev (initMulSpec aBits bBits zBits) bp hm hGates hpeel
      have h2 := evalBP_initMulSpec hEnv aBits bBits zBits
      omega

end FoldLean.BitVec
