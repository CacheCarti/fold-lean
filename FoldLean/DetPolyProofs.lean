import FoldLean.DetPoly

namespace FoldLean.Det

/-!
# FoldLean.DetPolyProofs: Zero-Trust Soundness of `DetPoly`

Proves `verifyDetExprZero_sound`: if `verifyDetExprZero e = true` (checked via `Eq.refl`),
then `evalDetExpr env e = 0` for all `env : Nat → Rat`, with zero extra axioms.
-/

def dCoeff (p n : Nat) : Rat := (p : Rat) - (n : Rat)

def evalPackedFrom (env : Nat → Rat) : Nat → Nat → Nat → Rat
  | 0, _, _ => 1
  | k + 1, idx, m => (env idx ^ (m % 16)) * evalPackedFrom env k (idx + 1) (m / 16)

def evalDPoly (env : Nat → Rat) (k : Nat) : DPoly → Rat
  | [] => 0
  | (m, p, n) :: rest => dCoeff p n * evalPackedFrom env k 0 m + evalDPoly env k rest

def Bounded : List Nat → Nat → Prop
  | [], m => m = 0
  | d :: ds, m => m % 16 ≤ d ∧ Bounded ds (m / 16)

def AllLt16 (b : List Nat) : Prop :=
  ∀ x ∈ b, x < 16

def PolyBounded (b : List Nat) (p : DPoly) : Prop :=
  ∀ t ∈ p, Bounded b t.1

theorem allLt16_iff (b : List Nat) : b.all (· < 16) = true ↔ AllLt16 b := by
  simp [AllLt16, List.all_eq_true]

theorem evalPackedFrom_zero (env : Nat → Rat) :
    ∀ k idx, evalPackedFrom env k idx 0 = 1
  | 0, _ => rfl
  | k + 1, idx => by simp [evalPackedFrom, evalPackedFrom_zero env k (idx + 1)]

theorem evalPackedFrom_pow16 (env : Nat → Rat) :
    ∀ i k idx, i < k → evalPackedFrom env k idx (16 ^ i) = env (idx + i)
  | 0, k + 1, idx, _ => by
    simp [evalPackedFrom, evalPackedFrom_zero]
  | i + 1, k + 1, idx, hi => by
    have hpow : 16 ^ (i + 1) = 16 * 16 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [evalPackedFrom, hpow, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide)]
    simp only [Rat.pow_zero, Rat.one_mul]
    rw [evalPackedFrom_pow16 env i k (idx + 1) (by omega), Nat.add_right_comm, Nat.add_assoc]

theorem bounded_zero : ∀ b, Bounded b 0
  | [] => rfl
  | _ :: ds => ⟨by simp, by simp [bounded_zero ds]⟩

theorem bounded_unitBound : ∀ i, Bounded (unitBound i) (16 ^ i)
  | 0 => ⟨by simp, by simp [Bounded]⟩
  | i + 1 => by
    have hpow : 16 ^ (i + 1) = 16 * 16 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : (16 * 16 ^ i) / 16 = 16 ^ i := Nat.mul_div_cancel_left (16 ^ i) (by decide)
    simp only [unitBound, Bounded, hpow, Nat.mul_mod_right, Nat.zero_le, hdiv, true_and]
    exact bounded_unitBound i

theorem bounded_mono_zipMax_l : ∀ b1 b2 m, Bounded b1 m → Bounded (zipMax b1 b2) m
  | [], _, m, hm => by
    subst hm; exact bounded_zero _
  | _ :: _, [], _, hm => hm
  | d1 :: ds1, d2 :: ds2, m, ⟨h0, h1⟩ => by
    simp only [zipMax, Bounded]
    exact ⟨Nat.le_trans h0 (Nat.le_max_left _ _), bounded_mono_zipMax_l ds1 ds2 (m / 16) h1⟩

theorem bounded_mono_zipMax_r : ∀ b1 b2 m, Bounded b2 m → Bounded (zipMax b1 b2) m
  | [], b2, _, hm => by simp [zipMax, hm]
  | _ :: _, [], m, hm => by
    subst hm; exact bounded_zero _
  | d1 :: ds1, d2 :: ds2, m, ⟨h0, h1⟩ => by
    simp only [zipMax, Bounded]
    exact ⟨Nat.le_trans h0 (Nat.le_max_right _ _), bounded_mono_zipMax_r ds1 ds2 (m / 16) h1⟩

theorem allLt16_zipMax_l {b1 b2 : List Nat} (h : AllLt16 (zipMax b1 b2)) : AllLt16 b1 := by
  induction b1 generalizing b2 with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    cases b2 with
    | nil => exact h
    | cons b bs =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · have h0 := h (max x b) (by simp [zipMax])
        omega
      · exact @ih bs (fun y hy => h y (by simp [zipMax]; exact Or.inr hy)) x hmem

theorem allLt16_zipMax_r {b1 b2 : List Nat} (h : AllLt16 (zipMax b1 b2)) : AllLt16 b2 := by
  induction b2 generalizing b1 with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    cases b1 with
    | nil => exact h
    | cons a as =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · have h0 := h (max a x) (by simp [zipMax])
        omega
      · exact @ih as (fun y hy => h y (by simp [zipMax]; exact Or.inr hy)) x hmem


theorem allLt16_zipAdd_l {b1 b2 : List Nat} (h : AllLt16 (zipAdd b1 b2)) : AllLt16 b1 := by
  induction b1 generalizing b2 with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    cases b2 with
    | nil => exact h
    | cons b bs =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · have h0 := h (x + b) (by simp [zipAdd])
        omega
      · exact @ih bs (fun y hy => h y (by simp [zipAdd]; exact Or.inr hy)) x hmem

theorem allLt16_zipAdd_r {b1 b2 : List Nat} (h : AllLt16 (zipAdd b1 b2)) : AllLt16 b2 := by
  induction b2 generalizing b1 with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    cases b1 with
    | nil => exact h
    | cons a as =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · have h0 := h (a + x) (by simp [zipAdd])
        omega
      · exact @ih as (fun y hy => h y (by simp [zipAdd]; exact Or.inr hy)) x hmem

theorem rat_pow_add (x : Rat) : ∀ a b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | a, 0 => by simp
  | a, b + 1 => by
    rw [← Nat.add_assoc, Rat.pow_succ, rat_pow_add x a b, Rat.pow_succ, Rat.mul_assoc]

theorem bounded_add (env : Nat → Rat) :
    ∀ b1 b2 m1 m2 k idx,
      Bounded b1 m1 → Bounded b2 m2 → AllLt16 (zipAdd b1 b2) →
      (zipAdd b1 b2).length ≤ k →
      Bounded (zipAdd b1 b2) (m1 + m2) ∧
      evalPackedFrom env k idx (m1 + m2) = evalPackedFrom env k idx m1 * evalPackedFrom env k idx m2
  | [], b2, m1, m2, k, idx, hm1, hm2, _, _ => by
    subst hm1
    simp only [zipAdd, Nat.zero_add, evalPackedFrom_zero]
    exact ⟨hm2, by rw [Rat.one_mul]⟩
  | b1, [], m1, m2, k, idx, hm1, hm2, _, _ => by
    subst hm2
    have hz : zipAdd b1 [] = b1 := by cases b1 <;> rfl
    rw [hz]
    simp only [Nat.add_zero, evalPackedFrom_zero]
    exact ⟨hm1, by rw [Rat.mul_one]⟩
  | d1 :: ds1, d2 :: ds2, m1, m2, k + 1, idx, ⟨h10, h11⟩, ⟨h20, h21⟩, hLt, hk => by
    have hHead : d1 + d2 < 16 := hLt (d1 + d2) (by simp [zipAdd])
    have hSum : m1 % 16 + m2 % 16 < 16 := by omega
    have hMod : (m1 + m2) % 16 = m1 % 16 + m2 % 16 := by omega
    have hDiv : (m1 + m2) / 16 = m1 / 16 + m2 / 16 := by omega
    have hTailLt : AllLt16 (zipAdd ds1 ds2) := fun x hx => hLt x (by simp [zipAdd, hx])
    have ih := bounded_add env ds1 ds2 (m1 / 16) (m2 / 16) k (idx + 1) h11 h21 hTailLt
      (by simp only [zipAdd, List.length_cons] at hk; omega)
    refine ⟨⟨by rw [hMod]; omega, by rw [hDiv]; exact ih.1⟩, ?_⟩
    simp only [evalPackedFrom, hMod, hDiv, ih.2, rat_pow_add]
    rw [Rat.mul_assoc, Rat.mul_assoc]
    congr 1
    rw [← Rat.mul_assoc, Rat.mul_comm (env idx ^ (m2 % 16)), Rat.mul_assoc]
  | _ :: _, _ :: _, _, _, 0, _, _, _, _, hk => by
    simp [zipAdd] at hk

theorem dCoeff_add_sub (p1 n1 p2 n2 : Nat) :
    dCoeff p1 n1 + dCoeff p2 n2 = dCoeff (p1 + p2) (n1 + n2) := by
  unfold dCoeff; grind

theorem dCoeff_neg (p n : Nat) :
    - dCoeff p n = dCoeff n p := by
  unfold dCoeff; grind

theorem dCoeff_mul (p1 n1 p2 n2 : Nat) :
    dCoeff p1 n1 * dCoeff p2 n2 = dCoeff (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) := by
  unfold dCoeff; grind

theorem rat_cast_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) :=
  Rat.ext (by simp) (by simp)

theorem rat_cast_sub (a b : Nat) (h : b ≤ a) : ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have h1 : a = (a - b) + b := by omega
  have h2 : (a : Rat) = ((a - b + b : Nat) : Rat) := congrArg Nat.cast h1
  rw [rat_cast_add] at h2
  grind

theorem evalDPoly_dMergeFuel (env : Nat → Rat) (k : Nat) (b : List Nat) :
    ∀ fuel p1 p2, p1.length + p2.length < fuel →
      PolyBounded b p1 → PolyBounded b p2 →
      PolyBounded b (dMergeFuel fuel p1 p2) ∧
      evalDPoly env k (dMergeFuel fuel p1 p2) = evalDPoly env k p1 + evalDPoly env k p2
  | 0, _, _, hlen, _, _ => by omega
  | _ + 1, [], p2, _, _, hb2 => by
    simp only [dMergeFuel, evalDPoly]
    exact ⟨hb2, by rw [Rat.zero_add]⟩
  | _ + 1, p1, [], _, hb1, _ => by
    cases p1 with
    | nil => exact ⟨hb1, by simp [dMergeFuel, evalDPoly]; grind⟩
    | cons _ _ =>
      simp only [dMergeFuel, evalDPoly]
      exact ⟨hb1, by rw [Rat.add_zero]⟩
  | fuel + 1, (m1, p1, n1) :: r1, (m2, p2, n2) :: r2, hlen, hb1, hb2 => by
    have hm1 : Bounded b m1 := hb1 (m1, p1, n1) List.mem_cons_self
    have hm2 : Bounded b m2 := hb2 (m2, p2, n2) List.mem_cons_self
    have hr1 : PolyBounded b r1 := fun t ht => hb1 t (List.mem_cons_of_mem _ ht)
    have hr2 : PolyBounded b r2 := fun t ht => hb2 t (List.mem_cons_of_mem _ ht)
    simp only [dMergeFuel]
    split
    · next hEq =>
      have hmEq : m1 = m2 := Nat.beq_eq_true_eq _ _ |>.mp hEq
      subst hmEq
      have ih := evalDPoly_dMergeFuel env k b fuel r1 r2 (by simp only [List.length_cons] at hlen; omega) hr1 hr2
      split
      · next hZ =>
        have hsp : p1 + p2 = n1 + n2 := Nat.beq_eq_true_eq _ _ |>.mp hZ
        refine ⟨ih.1, ?_⟩
        rw [ih.2]
        simp only [evalDPoly]
        have h0 : dCoeff p1 n1 + dCoeff p2 n2 = 0 := by
          rw [dCoeff_add_sub]; unfold dCoeff; rw [hsp]; grind
        have hmul : (dCoeff p1 n1 + dCoeff p2 n2) * evalPackedFrom env k 0 m1 = 0 := by
          rw [h0, Rat.zero_mul]
        rw [Rat.add_mul] at hmul
        grind
      · split
        · next hgt =>
          have hle : n1 + n2 ≤ p1 + p2 := by omega
          refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | hmem; exact hm1; exact ih.1 t hmem, ?_⟩
          simp only [evalDPoly, ih.2]
          have hC : dCoeff (p1 + p2 - (n1 + n2)) 0 = dCoeff p1 n1 + dCoeff p2 n2 := by
            unfold dCoeff; rw [rat_cast_sub _ _ hle, rat_cast_add, rat_cast_add]; grind
          rw [hC, Rat.add_mul]; grind
        · next hle_not =>
          have hle : p1 + p2 ≤ n1 + n2 := by omega
          refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | hmem; exact hm1; exact ih.1 t hmem, ?_⟩
          simp only [evalDPoly, ih.2]
          have hC : dCoeff 0 (n1 + n2 - (p1 + p2)) = dCoeff p1 n1 + dCoeff p2 n2 := by
            unfold dCoeff; rw [rat_cast_sub _ _ hle, rat_cast_add, rat_cast_add]; grind
          rw [hC, Rat.add_mul]; grind
    · split
      · have ih := evalDPoly_dMergeFuel env k b fuel r1 ((m2, p2, n2) :: r2) (by simp only [List.length_cons] at hlen ⊢; omega) hr1 hb2
        refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | hmem; exact hm1; exact ih.1 t hmem, ?_⟩
        simp only [evalDPoly, ih.2]; grind
      · have ih := evalDPoly_dMergeFuel env k b fuel ((m1, p1, n1) :: r1) r2 (by simp only [List.length_cons] at hlen ⊢; omega) hb1 hr2
        refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | hmem; exact hm2; exact ih.1 t hmem, ?_⟩
        simp only [evalDPoly, ih.2]; grind

theorem evalDPoly_dMerge (env : Nat → Rat) (k : Nat) (b : List Nat)
    (p1 p2 : DPoly) (hb1 : PolyBounded b p1) (hb2 : PolyBounded b p2) :
    PolyBounded b (dMerge p1 p2) ∧
    evalDPoly env k (dMerge p1 p2) = evalDPoly env k p1 + evalDPoly env k p2 :=
  evalDPoly_dMergeFuel env k b (p1.length + p2.length + 1) p1 p2 (by omega) hb1 hb2

theorem evalDPoly_dNeg (env : Nat → Rat) (k : Nat) (b : List Nat) :
    ∀ p : DPoly, PolyBounded b p →
      PolyBounded b (dNeg p) ∧ evalDPoly env k (dNeg p) = - evalDPoly env k p
  | [], _ => ⟨(fun _ h => nomatch h), by simp [dNeg, evalDPoly]⟩
  | (m, p, n) :: rest, hb => by
    have hm : Bounded b m := hb (m, p, n) List.mem_cons_self
    have ih := evalDPoly_dNeg env k b rest (fun t ht => hb t (List.mem_cons_of_mem _ ht))
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | hmem; exact hm; exact ih.1 t hmem, ?_⟩
    simp only [dNeg, evalDPoly, ih.2]
    rw [← dCoeff_neg]
    grind

theorem evalDPoly_dSub (env : Nat → Rat) (k : Nat) (b : List Nat)
    (p1 p2 : DPoly) (hb1 : PolyBounded b p1) (hb2 : PolyBounded b p2) :
    PolyBounded b (dSub p1 p2) ∧
    evalDPoly env k (dSub p1 p2) = evalDPoly env k p1 - evalDPoly env k p2 := by
  have hn := evalDPoly_dNeg env k b p2 hb2
  have hm := evalDPoly_dMerge env k b p1 (dNeg p2) hb1 hn.1
  refine ⟨hm.1, ?_⟩
  unfold dSub; rw [hm.2, hn.2]; grind

theorem evalDPoly_dScale (env : Nat → Rat) (k : Nat) (b1 b2 : List Nat)
    (hLt : AllLt16 (zipAdd b1 b2)) (hk : (zipAdd b1 b2).length ≤ k)
    (m1 p1 n1 : Nat) (hm1 : Bounded b1 m1) :
    ∀ p2 : DPoly, PolyBounded b2 p2 →
      PolyBounded (zipAdd b1 b2) (dScale m1 p1 n1 p2) ∧
      evalDPoly env k (dScale m1 p1 n1 p2) =
        dCoeff p1 n1 * evalPackedFrom env k 0 m1 * evalDPoly env k p2
  | [], _ => ⟨(fun _ h => nomatch h), by simp [dScale, evalDPoly]⟩
  | (m2, p2, n2) :: rest, hb2 => by
    have hm2 : Bounded b2 m2 := hb2 (m2, p2, n2) List.mem_cons_self
    have ha := bounded_add env b1 b2 m1 m2 k 0 hm1 hm2 hLt hk
    have ih := evalDPoly_dScale env k b1 b2 hLt hk m1 p1 n1 hm1 rest
      (fun t ht => hb2 t (List.mem_cons_of_mem _ ht))
    refine ⟨fun t ht => by rcases List.mem_cons.mp ht with rfl | hmem; exact ha.1; exact ih.1 t hmem, ?_⟩
    simp only [dScale, evalDPoly, ih.2, ha.2, ← dCoeff_mul]
    rw [Rat.mul_add]
    have h1 : (dCoeff p1 n1 * dCoeff p2 n2) * (evalPackedFrom env k 0 m1 * evalPackedFrom env k 0 m2) =
        dCoeff p1 n1 * evalPackedFrom env k 0 m1 * (dCoeff p2 n2 * evalPackedFrom env k 0 m2) := by
      grind
    rw [h1]

def evalDPolyList (env : Nat → Rat) (k : Nat) : List DPoly → Rat
  | [] => 0
  | p :: ps => evalDPoly env k p + evalDPolyList env k ps

theorem evalDPolyList_dMergeAdj (env : Nat → Rat) (k : Nat) (b : List Nat) :
    ∀ ps : List DPoly, (∀ p ∈ ps, PolyBounded b p) →
      (∀ p ∈ dMergeAdj ps, PolyBounded b p) ∧
      evalDPolyList env k (dMergeAdj ps) = evalDPolyList env k ps
  | [], _ => ⟨(fun _ h => nomatch h), rfl⟩
  | [p], hps => ⟨hps, rfl⟩
  | p1 :: p2 :: rest, hps => by
    have hb1 : PolyBounded b p1 := hps p1 (by simp)
    have hb2 : PolyBounded b p2 := hps p2 (by simp)
    have hm := evalDPoly_dMerge env k b p1 p2 hb1 hb2
    have ih := evalDPolyList_dMergeAdj env k b rest (fun p hp => hps p (by simp [hp]))
    refine ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hmem; exact hm.1; exact ih.1 p hmem, ?_⟩
    simp only [dMergeAdj, evalDPolyList, hm.2, ih.2]
    grind

theorem dMergeAdj_length : ∀ ps : List DPoly, (dMergeAdj ps).length ≤ ps.length
  | [] => by simp [dMergeAdj]
  | [_] => by simp [dMergeAdj]
  | _ :: _ :: rest => by
    have h := dMergeAdj_length rest
    simp only [dMergeAdj, List.length_cons]
    omega

theorem dMergeAdj_length_lt (p1 p2 : DPoly) (rest : List DPoly) :
    (dMergeAdj (p1 :: p2 :: rest)).length < (p1 :: p2 :: rest).length := by
  have h := dMergeAdj_length rest
  simp only [dMergeAdj, List.length_cons]
  omega

theorem evalDPolyList_dMergeAllFuel (env : Nat → Rat) (k : Nat) (b : List Nat) :
    ∀ fuel ps, ps.length < fuel → (∀ p ∈ ps, PolyBounded b p) →
      PolyBounded b (dMergeAllFuel fuel ps) ∧
      evalDPoly env k (dMergeAllFuel fuel ps) = evalDPolyList env k ps
  | 0, _, hlen, _ => by omega
  | _ + 1, [], _, _ => ⟨(fun _ h => nomatch h), rfl⟩
  | _ + 1, [p], _, hps => ⟨hps p (by simp), by simp [dMergeAllFuel, evalDPolyList]; grind⟩
  | fuel + 1, p1 :: p2 :: rest, hlen, hps => by
    have hadj := evalDPolyList_dMergeAdj env k b (p1 :: p2 :: rest) hps
    have hlt := dMergeAdj_length_lt p1 p2 rest
    have ih := evalDPolyList_dMergeAllFuel env k b fuel (dMergeAdj (p1 :: p2 :: rest)) (by omega) hadj.1
    exact ⟨ih.1, by simp only [dMergeAllFuel, ih.2, hadj.2]⟩

theorem evalDPoly_dMul (env : Nat → Rat) (k : Nat) (b1 b2 : List Nat)
    (hLt : AllLt16 (zipAdd b1 b2)) (hk : (zipAdd b1 b2).length ≤ k)
    (p1 p2 : DPoly) (hb1 : PolyBounded b1 p1) (hb2 : PolyBounded b2 p2) :
    PolyBounded (zipAdd b1 b2) (dMul p1 p2) ∧
    evalDPoly env k (dMul p1 p2) = evalDPoly env k p1 * evalDPoly env k p2 := by
  unfold dMul
  split
  · next hemp =>
    have hnil : p2 = [] := List.isEmpty_iff.mp hemp
    subst hnil
    refine ⟨(fun _ h => nomatch h), by simp [evalDPoly]⟩
  · let rows := p1.map fun (m, p, n) => dScale m p n p2
    have hrows_b : ∀ r ∈ rows, PolyBounded (zipAdd b1 b2) r := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨⟨m, p, n⟩, hm, rfl⟩
      exact (evalDPoly_dScale env k b1 b2 hLt hk m p n (hb1 _ hm) p2 hb2).1
    have hrows_e : evalDPolyList env k rows = evalDPoly env k p1 * evalDPoly env k p2 := by
      clear hrows_b
      induction p1 with
      | nil => simp [rows, evalDPolyList, evalDPoly]
      | cons hd tl ih =>
        rcases hd with ⟨m, p, n⟩
        have ih' := ih (fun t ht => hb1 t (List.mem_cons_of_mem _ ht))
        have hsc := (evalDPoly_dScale env k b1 b2 hLt hk m p n (hb1 _ List.mem_cons_self) p2 hb2).2
        simp only [rows, List.map_cons, evalDPolyList, evalDPoly] at ih' ⊢
        rw [hsc, ih', Rat.add_mul]
    have hAll := evalDPolyList_dMergeAllFuel env k (zipAdd b1 b2) (rows.length + 1) rows (by omega) hrows_b
    exact ⟨hAll.1, by rw [hAll.2, hrows_e]⟩
theorem polyBounded_mono_zipMax_l {b1 b2 : List Nat} {p : DPoly} (h : PolyBounded b1 p) :
    PolyBounded (zipMax b1 b2) p := fun t ht => bounded_mono_zipMax_l b1 b2 t.1 (h t ht)

theorem polyBounded_mono_zipMax_r {b1 b2 : List Nat} {p : DPoly} (h : PolyBounded b2 p) :
    PolyBounded (zipMax b1 b2) p := fun t ht => bounded_mono_zipMax_r b1 b2 t.1 (h t ht)

theorem zipMax_len_l : ∀ b1 b2 : List Nat, b1.length ≤ (zipMax b1 b2).length
  | [], _ => by simp
  | _ :: _, [] => by simp [zipMax]
  | _ :: as, _ :: bs => by simp [zipMax, zipMax_len_l as bs]

theorem zipMax_len_r : ∀ b1 b2 : List Nat, b2.length ≤ (zipMax b1 b2).length
  | [], _ => by simp [zipMax]
  | _ :: _, [] => by simp
  | _ :: as, _ :: bs => by simp [zipMax, zipMax_len_r as bs]

theorem zipAdd_len_l : ∀ b1 b2 : List Nat, b1.length ≤ (zipAdd b1 b2).length
  | [], _ => by simp
  | _ :: _, [] => by simp [zipAdd]
  | _ :: as, _ :: bs => by simp [zipAdd, zipAdd_len_l as bs]

theorem zipAdd_len_r : ∀ b1 b2 : List Nat, b2.length ≤ (zipAdd b1 b2).length
  | [], _ => by simp [zipAdd]
  | _ :: _, [] => by simp
  | _ :: as, _ :: bs => by simp [zipAdd, zipAdd_len_r as bs]

theorem evalDPoly_dDet2 (env : Nat → Rat) (k : Nat) (b11 b12 b21 b22 : List Nat)
    (hLt : AllLt16 (zipAdd (zipMax b11 b12) (zipMax b21 b22)))
    (hk : (zipAdd (zipMax b11 b12) (zipMax b21 b22)).length ≤ k)
    (p11 p12 p21 p22 : DPoly)
    (h11 : PolyBounded b11 p11) (h12 : PolyBounded b12 p12)
    (h21 : PolyBounded b21 p21) (h22 : PolyBounded b22 p22) :
    PolyBounded (zipAdd (zipMax b11 b12) (zipMax b21 b22)) (dDet2 p11 p12 p21 p22) ∧
    evalDPoly env k (dDet2 p11 p12 p21 p22) =
      det2 (evalDPoly env k p11) (evalDPoly env k p12) (evalDPoly env k p21) (evalDPoly env k p22) := by
  have hb11' : PolyBounded (zipMax b11 b12) p11 := polyBounded_mono_zipMax_l h11
  have hb12' : PolyBounded (zipMax b11 b12) p12 := polyBounded_mono_zipMax_r h12
  have hb21' : PolyBounded (zipMax b21 b22) p21 := polyBounded_mono_zipMax_l h21
  have hb22' : PolyBounded (zipMax b21 b22) p22 := polyBounded_mono_zipMax_r h22
  have hm1 := evalDPoly_dMul env k (zipMax b11 b12) (zipMax b21 b22) hLt hk p11 p22 hb11' hb22'
  have hm2 := evalDPoly_dMul env k (zipMax b11 b12) (zipMax b21 b22) hLt hk p12 p21 hb12' hb21'
  have hs := evalDPoly_dSub env k (zipAdd (zipMax b11 b12) (zipMax b21 b22)) _ _ hm1.1 hm2.1
  exact ⟨hs.1, by unfold dDet2 det2; rw [hs.2, hm1.2, hm2.2]⟩

theorem zipMax_idem : ∀ b : List Nat, zipMax b b = b
  | [] => rfl
  | a :: as => by simp [zipMax, zipMax_idem as]

theorem evalDPoly_dDet3 (env : Nat → Rat) (k : Nat) (b11 b12 b13 b21 b22 b23 b31 b32 b33 : List Nat)
    (hLt : AllLt16 (zipAdd (zipMax b11 (zipMax b12 b13)) (zipAdd (zipMax b21 (zipMax b22 b23)) (zipMax b31 (zipMax b32 b33)))))
    (hk : (zipAdd (zipMax b11 (zipMax b12 b13)) (zipAdd (zipMax b21 (zipMax b22 b23)) (zipMax b31 (zipMax b32 b33)))).length ≤ k)
    (p11 p12 p13 p21 p22 p23 p31 p32 p33 : DPoly)
    (h11 : PolyBounded b11 p11) (h12 : PolyBounded b12 p12) (h13 : PolyBounded b13 p13)
    (h21 : PolyBounded b21 p21) (h22 : PolyBounded b22 p22) (h23 : PolyBounded b23 p23)
    (h31 : PolyBounded b31 p31) (h32 : PolyBounded b32 p32) (h33 : PolyBounded b33 p33) :
    PolyBounded (zipAdd (zipMax b11 (zipMax b12 b13)) (zipAdd (zipMax b21 (zipMax b22 b23)) (zipMax b31 (zipMax b32 b33))))
      (dDet3 p11 p12 p13 p21 p22 p23 p31 p32 p33) ∧
    evalDPoly env k (dDet3 p11 p12 p13 p21 p22 p23 p31 p32 p33) =
      det3 (evalDPoly env k p11) (evalDPoly env k p12) (evalDPoly env k p13)
           (evalDPoly env k p21) (evalDPoly env k p22) (evalDPoly env k p23)
           (evalDPoly env k p31) (evalDPoly env k p32) (evalDPoly env k p33) := by
  let r1 := zipMax b11 (zipMax b12 b13)
  let r2 := zipMax b21 (zipMax b22 b23)
  let r3 := zipMax b31 (zipMax b32 b33)
  let b := zipAdd r1 (zipAdd r2 r3)
  have hLt23 : AllLt16 (zipAdd r2 r3) := allLt16_zipAdd_r hLt
  have hk23 : (zipAdd r2 r3).length ≤ k := Nat.le_trans (zipAdd_len_r r1 (zipAdd r2 r3)) hk
  have hr1_1 : PolyBounded r1 p11 := polyBounded_mono_zipMax_l h11
  have hr1_2 : PolyBounded r1 p12 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h12)
  have hr1_3 : PolyBounded r1 p13 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h13)
  have hr2_1 : PolyBounded r2 p21 := polyBounded_mono_zipMax_l h21
  have hr2_2 : PolyBounded r2 p22 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h22)
  have hr2_3 : PolyBounded r2 p23 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h23)
  have hr3_1 : PolyBounded r3 p31 := polyBounded_mono_zipMax_l h31
  have hr3_2 : PolyBounded r3 p32 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h32)
  have hr3_3 : PolyBounded r3 p33 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h33)
  have hd1 := evalDPoly_dDet2 env k r2 r2 r3 r3 (by simpa [zipMax_idem] using hLt23) (by simpa [zipMax_idem] using hk23) p22 p23 p32 p33 hr2_2 hr2_3 hr3_2 hr3_3
  have hd2 := evalDPoly_dDet2 env k r2 r2 r3 r3 (by simpa [zipMax_idem] using hLt23) (by simpa [zipMax_idem] using hk23) p21 p23 p31 p33 hr2_1 hr2_3 hr3_1 hr3_3
  have hd3 := evalDPoly_dDet2 env k r2 r2 r3 r3 (by simpa [zipMax_idem] using hLt23) (by simpa [zipMax_idem] using hk23) p21 p22 p31 p32 hr2_1 hr2_2 hr3_1 hr3_2
  have hd1b : PolyBounded (zipAdd r2 r3) (dDet2 p22 p23 p32 p33) := by simpa [zipMax_idem] using hd1.1
  have hd2b : PolyBounded (zipAdd r2 r3) (dDet2 p21 p23 p31 p33) := by simpa [zipMax_idem] using hd2.1
  have hd3b : PolyBounded (zipAdd r2 r3) (dDet2 p21 p22 p31 p32) := by simpa [zipMax_idem] using hd3.1
  have hm1 := evalDPoly_dMul env k r1 (zipAdd r2 r3) hLt hk p11 _ hr1_1 hd1b
  have hm2 := evalDPoly_dMul env k r1 (zipAdd r2 r3) hLt hk p12 _ hr1_2 hd2b
  have hm3 := evalDPoly_dMul env k r1 (zipAdd r2 r3) hLt hk p13 _ hr1_3 hd3b
  have hs := evalDPoly_dSub env k b _ _ hm1.1 hm2.1
  have ha := evalDPoly_dMerge env k b _ _ hs.1 hm3.1
  exact ⟨ha.1, by unfold dDet3 det3 det2 at *; rw [ha.2, hs.2, hm1.2, hm2.2, hm3.2, hd1.2, hd2.2, hd3.2]⟩

theorem evalDPoly_dDet4 (env : Nat → Rat) (k : Nat)
    (b11 b12 b13 b14 b21 b22 b23 b24 b31 b32 b33 b34 b41 b42 b43 b44 : List Nat)
    (hLt : AllLt16 (zipAdd (zipMax b11 (zipMax b12 (zipMax b13 b14)))
      (zipAdd (zipMax b21 (zipMax b22 (zipMax b23 b24)))
        (zipAdd (zipMax b31 (zipMax b32 (zipMax b33 b34))) (zipMax b41 (zipMax b42 (zipMax b43 b44)))))))
    (hk : (zipAdd (zipMax b11 (zipMax b12 (zipMax b13 b14)))
      (zipAdd (zipMax b21 (zipMax b22 (zipMax b23 b24)))
        (zipAdd (zipMax b31 (zipMax b32 (zipMax b33 b34))) (zipMax b41 (zipMax b42 (zipMax b43 b44)))))).length ≤ k)
    (p11 p12 p13 p14 p21 p22 p23 p24 p31 p32 p33 p34 p41 p42 p43 p44 : DPoly)
    (h11 : PolyBounded b11 p11) (h12 : PolyBounded b12 p12) (h13 : PolyBounded b13 p13) (h14 : PolyBounded b14 p14)
    (h21 : PolyBounded b21 p21) (h22 : PolyBounded b22 p22) (h23 : PolyBounded b23 p23) (h24 : PolyBounded b24 p24)
    (h31 : PolyBounded b31 p31) (h32 : PolyBounded b32 p32) (h33 : PolyBounded b33 p33) (h34 : PolyBounded b34 p34)
    (h41 : PolyBounded b41 p41) (h42 : PolyBounded b42 p42) (h43 : PolyBounded b43 p43) (h44 : PolyBounded b44 p44) :
    PolyBounded (zipAdd (zipMax b11 (zipMax b12 (zipMax b13 b14)))
      (zipAdd (zipMax b21 (zipMax b22 (zipMax b23 b24)))
        (zipAdd (zipMax b31 (zipMax b32 (zipMax b33 b34))) (zipMax b41 (zipMax b42 (zipMax b43 b44))))))
      (dDet4 p11 p12 p13 p14 p21 p22 p23 p24 p31 p32 p33 p34 p41 p42 p43 p44) ∧
    evalDPoly env k (dDet4 p11 p12 p13 p14 p21 p22 p23 p24 p31 p32 p33 p34 p41 p42 p43 p44) =
      det4 (evalDPoly env k p11) (evalDPoly env k p12) (evalDPoly env k p13) (evalDPoly env k p14)
           (evalDPoly env k p21) (evalDPoly env k p22) (evalDPoly env k p23) (evalDPoly env k p24)
           (evalDPoly env k p31) (evalDPoly env k p32) (evalDPoly env k p33) (evalDPoly env k p34)
           (evalDPoly env k p41) (evalDPoly env k p42) (evalDPoly env k p43) (evalDPoly env k p44) := by
  let r1 := zipMax b11 (zipMax b12 (zipMax b13 b14))
  let r2 := zipMax b21 (zipMax b22 (zipMax b23 b24))
  let r3 := zipMax b31 (zipMax b32 (zipMax b33 b34))
  let r4 := zipMax b41 (zipMax b42 (zipMax b43 b44))
  let b := zipAdd r1 (zipAdd r2 (zipAdd r3 r4))
  have hLt234 : AllLt16 (zipAdd r2 (zipAdd r3 r4)) := allLt16_zipAdd_r hLt
  have hk234 : (zipAdd r2 (zipAdd r3 r4)).length ≤ k := Nat.le_trans (zipAdd_len_r r1 _) hk
  have hr1_1 : PolyBounded r1 p11 := polyBounded_mono_zipMax_l h11
  have hr1_2 : PolyBounded r1 p12 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h12)
  have hr1_3 : PolyBounded r1 p13 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h13))
  have hr1_4 : PolyBounded r1 p14 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h14))
  have hr2_1 : PolyBounded r2 p21 := polyBounded_mono_zipMax_l h21
  have hr2_2 : PolyBounded r2 p22 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h22)
  have hr2_3 : PolyBounded r2 p23 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h23))
  have hr2_4 : PolyBounded r2 p24 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h24))
  have hr3_1 : PolyBounded r3 p31 := polyBounded_mono_zipMax_l h31
  have hr3_2 : PolyBounded r3 p32 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h32)
  have hr3_3 : PolyBounded r3 p33 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h33))
  have hr3_4 : PolyBounded r3 p34 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h34))
  have hr4_1 : PolyBounded r4 p41 := polyBounded_mono_zipMax_l h41
  have hr4_2 : PolyBounded r4 p42 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h42)
  have hr4_3 : PolyBounded r4 p43 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h43))
  have hr4_4 : PolyBounded r4 p44 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h44))
  have hLt' : AllLt16 (zipAdd (zipMax r2 (zipMax r2 r2)) (zipAdd (zipMax r3 (zipMax r3 r3)) (zipMax r4 (zipMax r4 r4)))) := by
    simpa [zipMax_idem] using hLt234
  have hk' : (zipAdd (zipMax r2 (zipMax r2 r2)) (zipAdd (zipMax r3 (zipMax r3 r3)) (zipMax r4 (zipMax r4 r4)))).length ≤ k := by
    simpa [zipMax_idem] using hk234
  have hd1 := evalDPoly_dDet3 env k r2 r2 r2 r3 r3 r3 r4 r4 r4 hLt' hk' p22 p23 p24 p32 p33 p34 p42 p43 p44 hr2_2 hr2_3 hr2_4 hr3_2 hr3_3 hr3_4 hr4_2 hr4_3 hr4_4
  have hd2 := evalDPoly_dDet3 env k r2 r2 r2 r3 r3 r3 r4 r4 r4 hLt' hk' p21 p23 p24 p31 p33 p34 p41 p43 p44 hr2_1 hr2_3 hr2_4 hr3_1 hr3_3 hr3_4 hr4_1 hr4_3 hr4_4
  have hd3 := evalDPoly_dDet3 env k r2 r2 r2 r3 r3 r3 r4 r4 r4 hLt' hk' p21 p22 p24 p31 p32 p34 p41 p42 p44 hr2_1 hr2_2 hr2_4 hr3_1 hr3_2 hr3_4 hr4_1 hr4_2 hr4_4
  have hd4 := evalDPoly_dDet3 env k r2 r2 r2 r3 r3 r3 r4 r4 r4 hLt' hk' p21 p22 p23 p31 p32 p33 p41 p42 p43 hr2_1 hr2_2 hr2_3 hr3_1 hr3_2 hr3_3 hr4_1 hr4_2 hr4_3
  have hd1b : PolyBounded (zipAdd r2 (zipAdd r3 r4)) (dDet3 p22 p23 p24 p32 p33 p34 p42 p43 p44) := by simpa [zipMax_idem] using hd1.1
  have hd2b : PolyBounded (zipAdd r2 (zipAdd r3 r4)) (dDet3 p21 p23 p24 p31 p33 p34 p41 p43 p44) := by simpa [zipMax_idem] using hd2.1
  have hd3b : PolyBounded (zipAdd r2 (zipAdd r3 r4)) (dDet3 p21 p22 p24 p31 p32 p34 p41 p42 p44) := by simpa [zipMax_idem] using hd3.1
  have hd4b : PolyBounded (zipAdd r2 (zipAdd r3 r4)) (dDet3 p21 p22 p23 p31 p32 p33 p41 p42 p43) := by simpa [zipMax_idem] using hd4.1
  have hm1 := evalDPoly_dMul env k r1 _ hLt hk p11 _ hr1_1 hd1b
  have hm2 := evalDPoly_dMul env k r1 _ hLt hk p12 _ hr1_2 hd2b
  have hm3 := evalDPoly_dMul env k r1 _ hLt hk p13 _ hr1_3 hd3b
  have hm4 := evalDPoly_dMul env k r1 _ hLt hk p14 _ hr1_4 hd4b
  have hs1 := evalDPoly_dSub env k b _ _ hm1.1 hm2.1
  have ha1 := evalDPoly_dMerge env k b _ _ hs1.1 hm3.1
  have hs2 := evalDPoly_dSub env k b _ _ ha1.1 hm4.1
  exact ⟨hs2.1, by unfold dDet4 det4; rw [hs2.2, ha1.2, hs1.2, hm1.2, hm2.2, hm3.2, hm4.2, hd1.2, hd2.2, hd3.2, hd4.2]⟩


theorem evalDPoly_dDet5 (env : Nat → Rat) (k : Nat)
    (b11 b12 b13 b14 b15 b21 b22 b23 b24 b25 b31 b32 b33 b34 b35 b41 b42 b43 b44 b45 b51 b52 b53 b54 b55 : List Nat)
    (hLt : AllLt16 (zipAdd (zipMax b11 (zipMax b12 (zipMax b13 (zipMax b14 b15))))
      (zipAdd (zipMax b21 (zipMax b22 (zipMax b23 (zipMax b24 b25))))
        (zipAdd (zipMax b31 (zipMax b32 (zipMax b33 (zipMax b34 b35))))
          (zipAdd (zipMax b41 (zipMax b42 (zipMax b43 (zipMax b44 b45))))
            (zipMax b51 (zipMax b52 (zipMax b53 (zipMax b54 b55)))))))))
    (hk : (zipAdd (zipMax b11 (zipMax b12 (zipMax b13 (zipMax b14 b15))))
      (zipAdd (zipMax b21 (zipMax b22 (zipMax b23 (zipMax b24 b25))))
        (zipAdd (zipMax b31 (zipMax b32 (zipMax b33 (zipMax b34 b35))))
          (zipAdd (zipMax b41 (zipMax b42 (zipMax b43 (zipMax b44 b45))))
            (zipMax b51 (zipMax b52 (zipMax b53 (zipMax b54 b55)))))))).length ≤ k)
    (p11 p12 p13 p14 p15 p21 p22 p23 p24 p25 p31 p32 p33 p34 p35 p41 p42 p43 p44 p45 p51 p52 p53 p54 p55 : DPoly)
    (h11 : PolyBounded b11 p11) (h12 : PolyBounded b12 p12) (h13 : PolyBounded b13 p13) (h14 : PolyBounded b14 p14) (h15 : PolyBounded b15 p15)
    (h21 : PolyBounded b21 p21) (h22 : PolyBounded b22 p22) (h23 : PolyBounded b23 p23) (h24 : PolyBounded b24 p24) (h25 : PolyBounded b25 p25)
    (h31 : PolyBounded b31 p31) (h32 : PolyBounded b32 p32) (h33 : PolyBounded b33 p33) (h34 : PolyBounded b34 p34) (h35 : PolyBounded b35 p35)
    (h41 : PolyBounded b41 p41) (h42 : PolyBounded b42 p42) (h43 : PolyBounded b43 p43) (h44 : PolyBounded b44 p44) (h45 : PolyBounded b45 p45)
    (h51 : PolyBounded b51 p51) (h52 : PolyBounded b52 p52) (h53 : PolyBounded b53 p53) (h54 : PolyBounded b54 p54) (h55 : PolyBounded b55 p55) :
    PolyBounded (zipAdd (zipMax b11 (zipMax b12 (zipMax b13 (zipMax b14 b15))))
      (zipAdd (zipMax b21 (zipMax b22 (zipMax b23 (zipMax b24 b25))))
        (zipAdd (zipMax b31 (zipMax b32 (zipMax b33 (zipMax b34 b35))))
          (zipAdd (zipMax b41 (zipMax b42 (zipMax b43 (zipMax b44 b45))))
            (zipMax b51 (zipMax b52 (zipMax b53 (zipMax b54 b55))))))))
      (dDet5 p11 p12 p13 p14 p15 p21 p22 p23 p24 p25 p31 p32 p33 p34 p35 p41 p42 p43 p44 p45 p51 p52 p53 p54 p55) ∧
    evalDPoly env k (dDet5 p11 p12 p13 p14 p15 p21 p22 p23 p24 p25 p31 p32 p33 p34 p35 p41 p42 p43 p44 p45 p51 p52 p53 p54 p55) =
      det5 (evalDPoly env k p11) (evalDPoly env k p12) (evalDPoly env k p13) (evalDPoly env k p14) (evalDPoly env k p15)
           (evalDPoly env k p21) (evalDPoly env k p22) (evalDPoly env k p23) (evalDPoly env k p24) (evalDPoly env k p25)
           (evalDPoly env k p31) (evalDPoly env k p32) (evalDPoly env k p33) (evalDPoly env k p34) (evalDPoly env k p35)
           (evalDPoly env k p41) (evalDPoly env k p42) (evalDPoly env k p43) (evalDPoly env k p44) (evalDPoly env k p45)
           (evalDPoly env k p51) (evalDPoly env k p52) (evalDPoly env k p53) (evalDPoly env k p54) (evalDPoly env k p55) := by
  let r1 := zipMax b11 (zipMax b12 (zipMax b13 (zipMax b14 b15)))
  let r2 := zipMax b21 (zipMax b22 (zipMax b23 (zipMax b24 b25)))
  let r3 := zipMax b31 (zipMax b32 (zipMax b33 (zipMax b34 b35)))
  let r4 := zipMax b41 (zipMax b42 (zipMax b43 (zipMax b44 b45)))
  let r5 := zipMax b51 (zipMax b52 (zipMax b53 (zipMax b54 b55)))
  let b := zipAdd r1 (zipAdd r2 (zipAdd r3 (zipAdd r4 r5)))
  have hLt25 : AllLt16 (zipAdd r2 (zipAdd r3 (zipAdd r4 r5))) := allLt16_zipAdd_r hLt
  have hk25 : (zipAdd r2 (zipAdd r3 (zipAdd r4 r5))).length ≤ k := Nat.le_trans (zipAdd_len_r r1 _) hk
  have hr1_1 : PolyBounded r1 p11 := polyBounded_mono_zipMax_l h11
  have hr1_2 : PolyBounded r1 p12 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h12)
  have hr1_3 : PolyBounded r1 p13 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h13))
  have hr1_4 : PolyBounded r1 p14 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h14)))
  have hr1_5 : PolyBounded r1 p15 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h15)))
  have hr2_1 : PolyBounded r2 p21 := polyBounded_mono_zipMax_l h21
  have hr2_2 : PolyBounded r2 p22 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h22)
  have hr2_3 : PolyBounded r2 p23 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h23))
  have hr2_4 : PolyBounded r2 p24 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h24)))
  have hr2_5 : PolyBounded r2 p25 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h25)))
  have hr3_1 : PolyBounded r3 p31 := polyBounded_mono_zipMax_l h31
  have hr3_2 : PolyBounded r3 p32 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h32)
  have hr3_3 : PolyBounded r3 p33 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h33))
  have hr3_4 : PolyBounded r3 p34 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h34)))
  have hr3_5 : PolyBounded r3 p35 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h35)))
  have hr4_1 : PolyBounded r4 p41 := polyBounded_mono_zipMax_l h41
  have hr4_2 : PolyBounded r4 p42 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h42)
  have hr4_3 : PolyBounded r4 p43 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h43))
  have hr4_4 : PolyBounded r4 p44 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h44)))
  have hr4_5 : PolyBounded r4 p45 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h45)))
  have hr5_1 : PolyBounded r5 p51 := polyBounded_mono_zipMax_l h51
  have hr5_2 : PolyBounded r5 p52 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h52)
  have hr5_3 : PolyBounded r5 p53 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h53))
  have hr5_4 : PolyBounded r5 p54 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_l h54)))
  have hr5_5 : PolyBounded r5 p55 := polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r (polyBounded_mono_zipMax_r h55)))
  have hLt' : AllLt16 (zipAdd (zipMax r2 (zipMax r2 (zipMax r2 r2))) (zipAdd (zipMax r3 (zipMax r3 (zipMax r3 r3))) (zipAdd (zipMax r4 (zipMax r4 (zipMax r4 r4))) (zipMax r5 (zipMax r5 (zipMax r5 r5)))))) := by
    simpa [zipMax_idem] using hLt25
  have hk' : (zipAdd (zipMax r2 (zipMax r2 (zipMax r2 r2))) (zipAdd (zipMax r3 (zipMax r3 (zipMax r3 r3))) (zipAdd (zipMax r4 (zipMax r4 (zipMax r4 r4))) (zipMax r5 (zipMax r5 (zipMax r5 r5)))))).length ≤ k := by
    simpa [zipMax_idem] using hk25
  have hd1 := evalDPoly_dDet4 env k r2 r2 r2 r2 r3 r3 r3 r3 r4 r4 r4 r4 r5 r5 r5 r5 hLt' hk' p22 p23 p24 p25 p32 p33 p34 p35 p42 p43 p44 p45 p52 p53 p54 p55 hr2_2 hr2_3 hr2_4 hr2_5 hr3_2 hr3_3 hr3_4 hr3_5 hr4_2 hr4_3 hr4_4 hr4_5 hr5_2 hr5_3 hr5_4 hr5_5
  have hd2 := evalDPoly_dDet4 env k r2 r2 r2 r2 r3 r3 r3 r3 r4 r4 r4 r4 r5 r5 r5 r5 hLt' hk' p21 p23 p24 p25 p31 p33 p34 p35 p41 p43 p44 p45 p51 p53 p54 p55 hr2_1 hr2_3 hr2_4 hr2_5 hr3_1 hr3_3 hr3_4 hr3_5 hr4_1 hr4_3 hr4_4 hr4_5 hr5_1 hr5_3 hr5_4 hr5_5
  have hd3 := evalDPoly_dDet4 env k r2 r2 r2 r2 r3 r3 r3 r3 r4 r4 r4 r4 r5 r5 r5 r5 hLt' hk' p21 p22 p24 p25 p31 p32 p34 p35 p41 p42 p44 p45 p51 p52 p54 p55 hr2_1 hr2_2 hr2_4 hr2_5 hr3_1 hr3_2 hr3_4 hr3_5 hr4_1 hr4_2 hr4_4 hr4_5 hr5_1 hr5_2 hr5_4 hr5_5
  have hd4 := evalDPoly_dDet4 env k r2 r2 r2 r2 r3 r3 r3 r3 r4 r4 r4 r4 r5 r5 r5 r5 hLt' hk' p21 p22 p23 p25 p31 p32 p33 p35 p41 p42 p43 p45 p51 p52 p53 p55 hr2_1 hr2_2 hr2_3 hr2_5 hr3_1 hr3_2 hr3_3 hr3_5 hr4_1 hr4_2 hr4_3 hr4_5 hr5_1 hr5_2 hr5_3 hr5_5
  have hd5 := evalDPoly_dDet4 env k r2 r2 r2 r2 r3 r3 r3 r3 r4 r4 r4 r4 r5 r5 r5 r5 hLt' hk' p21 p22 p23 p24 p31 p32 p33 p34 p41 p42 p43 p44 p51 p52 p53 p54 hr2_1 hr2_2 hr2_3 hr2_4 hr3_1 hr3_2 hr3_3 hr3_4 hr4_1 hr4_2 hr4_3 hr4_4 hr5_1 hr5_2 hr5_3 hr5_4
  have hd1b : PolyBounded (zipAdd r2 (zipAdd r3 (zipAdd r4 r5))) (dDet4 p22 p23 p24 p25 p32 p33 p34 p35 p42 p43 p44 p45 p52 p53 p54 p55) := by simpa [zipMax_idem] using hd1.1
  have hd2b : PolyBounded (zipAdd r2 (zipAdd r3 (zipAdd r4 r5))) (dDet4 p21 p23 p24 p25 p31 p33 p34 p35 p41 p43 p44 p45 p51 p53 p54 p55) := by simpa [zipMax_idem] using hd2.1
  have hd3b : PolyBounded (zipAdd r2 (zipAdd r3 (zipAdd r4 r5))) (dDet4 p21 p22 p24 p25 p31 p32 p34 p35 p41 p42 p44 p45 p51 p52 p54 p55) := by simpa [zipMax_idem] using hd3.1
  have hd4b : PolyBounded (zipAdd r2 (zipAdd r3 (zipAdd r4 r5))) (dDet4 p21 p22 p23 p25 p31 p32 p33 p35 p41 p42 p43 p45 p51 p52 p53 p55) := by simpa [zipMax_idem] using hd4.1
  have hd5b : PolyBounded (zipAdd r2 (zipAdd r3 (zipAdd r4 r5))) (dDet4 p21 p22 p23 p24 p31 p32 p33 p34 p41 p42 p43 p44 p51 p52 p53 p54) := by simpa [zipMax_idem] using hd5.1
  have hm1 := evalDPoly_dMul env k r1 _ hLt hk p11 _ hr1_1 hd1b
  have hm2 := evalDPoly_dMul env k r1 _ hLt hk p12 _ hr1_2 hd2b
  have hm3 := evalDPoly_dMul env k r1 _ hLt hk p13 _ hr1_3 hd3b
  have hm4 := evalDPoly_dMul env k r1 _ hLt hk p14 _ hr1_4 hd4b
  have hm5 := evalDPoly_dMul env k r1 _ hLt hk p15 _ hr1_5 hd5b
  have hs1 := evalDPoly_dSub env k b _ _ hm1.1 hm2.1
  have ha1 := evalDPoly_dMerge env k b _ _ hs1.1 hm3.1
  have hs2 := evalDPoly_dSub env k b _ _ ha1.1 hm4.1
  have ha2 := evalDPoly_dMerge env k b _ _ hs2.1 hm5.1
  exact ⟨ha2.1, by unfold dDet5 det5; rw [ha2.2, hs2.2, ha1.2, hs1.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hd1.2, hd2.2, hd3.2, hd4.2, hd5.2]⟩

theorem unitBound_length : ∀ i, (unitBound i).length = i + 1
  | 0 => rfl
  | i + 1 => by simp [unitBound, unitBound_length i]

theorem evalDPoly_compileDet (env : Nat → Rat) (k : Nat) :
    ∀ e : DetExpr, AllLt16 (exprBounds e) → (exprBounds e).length ≤ k →
      PolyBounded (exprBounds e) (compileDet e) ∧
      evalDPoly env k (compileDet e) = evalDetExpr env e
  | .const p n, _, _ => by
    simp only [compileDet, exprBounds, evalDetExpr]
    split
    · next h =>
      have hp : p = n := Nat.beq_eq_true_eq _ _ |>.mp h
      subst hp; refine ⟨(fun _ h0 => nomatch h0), by simp [evalDPoly]; grind⟩
    · split
      · next hgt =>
        refine ⟨fun t ht => by simp at ht; subst ht; exact rfl, ?_⟩
        simp only [evalDPoly, evalPackedFrom_zero, Rat.mul_one, Rat.add_zero, dCoeff]
        rw [rat_cast_sub p n (by omega)]; grind
      · next hng =>
        refine ⟨fun t ht => by simp at ht; subst ht; exact rfl, ?_⟩
        simp only [evalDPoly, evalPackedFrom_zero, Rat.mul_one, Rat.add_zero, dCoeff]
        rw [rat_cast_sub n p (by omega)]; grind
  | .var i, _, hk => by
    simp only [compileDet, exprBounds, evalDetExpr]
    refine ⟨fun t ht => by simp at ht; subst ht; exact bounded_unitBound i, ?_⟩
    simp only [evalDPoly, Rat.add_zero, dCoeff]
    rw [show ((1 : Nat) : Rat) - ((0 : Nat) : Rat) = 1 from by grind, Rat.one_mul]
    have hi : i < k := by have := unitBound_length i; simp only [exprBounds] at hk; omega
    simpa using evalPackedFrom_pow16 env i k 0 hi
  | .neg e, hLt, hk => by
    have ih := evalDPoly_compileDet env k e hLt hk
    have hn := evalDPoly_dNeg env k (exprBounds e) (compileDet e) ih.1
    exact ⟨hn.1, by simp [compileDet, evalDetExpr, hn.2, ih.2]⟩
  | .add a b, hLt, hk => by
    have iha := evalDPoly_compileDet env k a (allLt16_zipMax_l hLt) (Nat.le_trans (zipMax_len_l _ _) hk)
    have ihb := evalDPoly_compileDet env k b (allLt16_zipMax_r hLt) (Nat.le_trans (zipMax_len_r _ _) hk)
    have hm := evalDPoly_dMerge env k (zipMax (exprBounds a) (exprBounds b)) (compileDet a) (compileDet b)
      (polyBounded_mono_zipMax_l iha.1) (polyBounded_mono_zipMax_r ihb.1)
    exact ⟨hm.1, by simp [compileDet, evalDetExpr, hm.2, iha.2, ihb.2]⟩
  | .sub a b, hLt, hk => by
    have iha := evalDPoly_compileDet env k a (allLt16_zipMax_l hLt) (Nat.le_trans (zipMax_len_l _ _) hk)
    have ihb := evalDPoly_compileDet env k b (allLt16_zipMax_r hLt) (Nat.le_trans (zipMax_len_r _ _) hk)
    have hs := evalDPoly_dSub env k (zipMax (exprBounds a) (exprBounds b)) (compileDet a) (compileDet b)
      (polyBounded_mono_zipMax_l iha.1) (polyBounded_mono_zipMax_r ihb.1)
    exact ⟨hs.1, by simp [compileDet, evalDetExpr, hs.2, iha.2, ihb.2]⟩
  | .mul a b, hLt, hk => by
    have iha := evalDPoly_compileDet env k a (allLt16_zipAdd_l hLt) (Nat.le_trans (zipAdd_len_l _ _) hk)
    have ihb := evalDPoly_compileDet env k b (allLt16_zipAdd_r hLt) (Nat.le_trans (zipAdd_len_r _ _) hk)
    have hm := evalDPoly_dMul env k (exprBounds a) (exprBounds b) hLt hk (compileDet a) (compileDet b) iha.1 ihb.1
    exact ⟨hm.1, by simp [compileDet, evalDetExpr, hm.2, iha.2, ihb.2]⟩
  | .det2 a11 a12 a21 a22, hLt, hk => by
    have hr1 := allLt16_zipAdd_l hLt; have hr2 := allLt16_zipAdd_r hLt
    have hk1 := Nat.le_trans (zipAdd_len_l _ _) hk; have hk2 := Nat.le_trans (zipAdd_len_r _ _) hk
    have h11 := evalDPoly_compileDet env k a11 (allLt16_zipMax_l hr1) (Nat.le_trans (zipMax_len_l _ _) hk1)
    have h12 := evalDPoly_compileDet env k a12 (allLt16_zipMax_r hr1) (Nat.le_trans (zipMax_len_r _ _) hk1)
    have h21 := evalDPoly_compileDet env k a21 (allLt16_zipMax_l hr2) (Nat.le_trans (zipMax_len_l _ _) hk2)
    have h22 := evalDPoly_compileDet env k a22 (allLt16_zipMax_r hr2) (Nat.le_trans (zipMax_len_r _ _) hk2)
    have hd := evalDPoly_dDet2 env k _ _ _ _ hLt hk _ _ _ _ h11.1 h12.1 h21.1 h22.1
    exact ⟨hd.1, by simp [compileDet, evalDetExpr, hd.2, h11.2, h12.2, h21.2, h22.2]⟩
  | .det3 a11 a12 a13 a21 a22 a23 a31 a32 a33, hLt, hk => by
    have hr1 := allLt16_zipAdd_l hLt; have hr23 := allLt16_zipAdd_r hLt
    have hr2 := allLt16_zipAdd_l hr23; have hr3 := allLt16_zipAdd_r hr23
    have hk1 := Nat.le_trans (zipAdd_len_l _ _) hk; have hk23 := Nat.le_trans (zipAdd_len_r _ _) hk
    have hk2 := Nat.le_trans (zipAdd_len_l _ _) hk23; have hk3 := Nat.le_trans (zipAdd_len_r _ _) hk23
    have h11 := evalDPoly_compileDet env k a11 (allLt16_zipMax_l hr1) (Nat.le_trans (zipMax_len_l _ _) hk1)
    have h12 := evalDPoly_compileDet env k a12 (allLt16_zipMax_l (allLt16_zipMax_r hr1)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk1))
    have h13 := evalDPoly_compileDet env k a13 (allLt16_zipMax_r (allLt16_zipMax_r hr1)) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk1))
    have h21 := evalDPoly_compileDet env k a21 (allLt16_zipMax_l hr2) (Nat.le_trans (zipMax_len_l _ _) hk2)
    have h22 := evalDPoly_compileDet env k a22 (allLt16_zipMax_l (allLt16_zipMax_r hr2)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk2))
    have h23 := evalDPoly_compileDet env k a23 (allLt16_zipMax_r (allLt16_zipMax_r hr2)) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk2))
    have h31 := evalDPoly_compileDet env k a31 (allLt16_zipMax_l hr3) (Nat.le_trans (zipMax_len_l _ _) hk3)
    have h32 := evalDPoly_compileDet env k a32 (allLt16_zipMax_l (allLt16_zipMax_r hr3)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk3))
    have h33 := evalDPoly_compileDet env k a33 (allLt16_zipMax_r (allLt16_zipMax_r hr3)) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk3))
    have hd := evalDPoly_dDet3 env k _ _ _ _ _ _ _ _ _ hLt hk _ _ _ _ _ _ _ _ _ h11.1 h12.1 h13.1 h21.1 h22.1 h23.1 h31.1 h32.1 h33.1
    exact ⟨hd.1, by simp [compileDet, evalDetExpr, hd.2, h11.2, h12.2, h13.2, h21.2, h22.2, h23.2, h31.2, h32.2, h33.2]⟩
  | .det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44, hLt, hk => by
    have hr1 := allLt16_zipAdd_l hLt; have hr234 := allLt16_zipAdd_r hLt
    have hr2 := allLt16_zipAdd_l hr234; have hr34 := allLt16_zipAdd_r hr234
    have hr3 := allLt16_zipAdd_l hr34; have hr4 := allLt16_zipAdd_r hr34
    have hk1 := Nat.le_trans (zipAdd_len_l _ _) hk; have hk234 := Nat.le_trans (zipAdd_len_r _ _) hk
    have hk2 := Nat.le_trans (zipAdd_len_l _ _) hk234; have hk34 := Nat.le_trans (zipAdd_len_r _ _) hk234
    have hk3 := Nat.le_trans (zipAdd_len_l _ _) hk34; have hk4 := Nat.le_trans (zipAdd_len_r _ _) hk34
    have h11 := evalDPoly_compileDet env k a11 (allLt16_zipMax_l hr1) (Nat.le_trans (zipMax_len_l _ _) hk1)
    have h12 := evalDPoly_compileDet env k a12 (allLt16_zipMax_l (allLt16_zipMax_r hr1)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk1))
    have h13 := evalDPoly_compileDet env k a13 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r hr1))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk1)))
    have h14 := evalDPoly_compileDet env k a14 (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr1))) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk1)))
    have h21 := evalDPoly_compileDet env k a21 (allLt16_zipMax_l hr2) (Nat.le_trans (zipMax_len_l _ _) hk2)
    have h22 := evalDPoly_compileDet env k a22 (allLt16_zipMax_l (allLt16_zipMax_r hr2)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk2))
    have h23 := evalDPoly_compileDet env k a23 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r hr2))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk2)))
    have h24 := evalDPoly_compileDet env k a24 (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr2))) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk2)))
    have h31 := evalDPoly_compileDet env k a31 (allLt16_zipMax_l hr3) (Nat.le_trans (zipMax_len_l _ _) hk3)
    have h32 := evalDPoly_compileDet env k a32 (allLt16_zipMax_l (allLt16_zipMax_r hr3)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk3))
    have h33 := evalDPoly_compileDet env k a33 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r hr3))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk3)))
    have h34 := evalDPoly_compileDet env k a34 (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr3))) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk3)))
    have h41 := evalDPoly_compileDet env k a41 (allLt16_zipMax_l hr4) (Nat.le_trans (zipMax_len_l _ _) hk4)
    have h42 := evalDPoly_compileDet env k a42 (allLt16_zipMax_l (allLt16_zipMax_r hr4)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk4))
    have h43 := evalDPoly_compileDet env k a43 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r hr4))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk4)))
    have h44 := evalDPoly_compileDet env k a44 (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr4))) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk4)))
    have hd := evalDPoly_dDet4 env k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLt hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h11.1 h12.1 h13.1 h14.1 h21.1 h22.1 h23.1 h24.1 h31.1 h32.1 h33.1 h34.1 h41.1 h42.1 h43.1 h44.1
    exact ⟨hd.1, by simp [compileDet, evalDetExpr, hd.2, h11.2, h12.2, h13.2, h14.2, h21.2, h22.2, h23.2, h24.2, h31.2, h32.2, h33.2, h34.2, h41.2, h42.2, h43.2, h44.2]⟩
  | .det5 a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
          a41 a42 a43 a44 a45 a51 a52 a53 a54 a55, hLt, hk => by
    have hr1 := allLt16_zipAdd_l hLt; have hr25 := allLt16_zipAdd_r hLt
    have hr2 := allLt16_zipAdd_l hr25; have hr35 := allLt16_zipAdd_r hr25
    have hr3 := allLt16_zipAdd_l hr35; have hr45 := allLt16_zipAdd_r hr35
    have hr4 := allLt16_zipAdd_l hr45; have hr5 := allLt16_zipAdd_r hr45
    have hk1 := Nat.le_trans (zipAdd_len_l _ _) hk; have hk25 := Nat.le_trans (zipAdd_len_r _ _) hk
    have hk2 := Nat.le_trans (zipAdd_len_l _ _) hk25; have hk35 := Nat.le_trans (zipAdd_len_r _ _) hk25
    have hk3 := Nat.le_trans (zipAdd_len_l _ _) hk35; have hk45 := Nat.le_trans (zipAdd_len_r _ _) hk35
    have hk4 := Nat.le_trans (zipAdd_len_l _ _) hk45; have hk5 := Nat.le_trans (zipAdd_len_r _ _) hk45
    have h11 := evalDPoly_compileDet env k a11 (allLt16_zipMax_l hr1) (Nat.le_trans (zipMax_len_l _ _) hk1)
    have h12 := evalDPoly_compileDet env k a12 (allLt16_zipMax_l (allLt16_zipMax_r hr1)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk1))
    have h13 := evalDPoly_compileDet env k a13 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r hr1))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk1)))
    have h14 := evalDPoly_compileDet env k a14 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr1)))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk1))))
    have h15 := evalDPoly_compileDet env k a15 (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr1)))) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk1))))
    have h21 := evalDPoly_compileDet env k a21 (allLt16_zipMax_l hr2) (Nat.le_trans (zipMax_len_l _ _) hk2)
    have h22 := evalDPoly_compileDet env k a22 (allLt16_zipMax_l (allLt16_zipMax_r hr2)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk2))
    have h23 := evalDPoly_compileDet env k a23 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r hr2))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk2)))
    have h24 := evalDPoly_compileDet env k a24 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr2)))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk2))))
    have h25 := evalDPoly_compileDet env k a25 (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr2)))) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk2))))
    have h31 := evalDPoly_compileDet env k a31 (allLt16_zipMax_l hr3) (Nat.le_trans (zipMax_len_l _ _) hk3)
    have h32 := evalDPoly_compileDet env k a32 (allLt16_zipMax_l (allLt16_zipMax_r hr3)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk3))
    have h33 := evalDPoly_compileDet env k a33 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r hr3))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk3)))
    have h34 := evalDPoly_compileDet env k a34 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr3)))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk3))))
    have h35 := evalDPoly_compileDet env k a35 (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr3)))) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk3))))
    have h41 := evalDPoly_compileDet env k a41 (allLt16_zipMax_l hr4) (Nat.le_trans (zipMax_len_l _ _) hk4)
    have h42 := evalDPoly_compileDet env k a42 (allLt16_zipMax_l (allLt16_zipMax_r hr4)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk4))
    have h43 := evalDPoly_compileDet env k a43 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r hr4))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk4)))
    have h44 := evalDPoly_compileDet env k a44 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr4)))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk4))))
    have h45 := evalDPoly_compileDet env k a45 (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr4)))) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk4))))
    have h51 := evalDPoly_compileDet env k a51 (allLt16_zipMax_l hr5) (Nat.le_trans (zipMax_len_l _ _) hk5)
    have h52 := evalDPoly_compileDet env k a52 (allLt16_zipMax_l (allLt16_zipMax_r hr5)) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) hk5))
    have h53 := evalDPoly_compileDet env k a53 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r hr5))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk5)))
    have h54 := evalDPoly_compileDet env k a54 (allLt16_zipMax_l (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr5)))) (Nat.le_trans (zipMax_len_l _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk5))))
    have h55 := evalDPoly_compileDet env k a55 (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r (allLt16_zipMax_r hr5)))) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) (Nat.le_trans (zipMax_len_r _ _) hk5))))
    have hd := evalDPoly_dDet5 env k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLt hk
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h11.1 h12.1 h13.1 h14.1 h15.1 h21.1 h22.1 h23.1 h24.1 h25.1
      h31.1 h32.1 h33.1 h34.1 h35.1 h41.1 h42.1 h43.1 h44.1 h45.1 h51.1 h52.1 h53.1 h54.1 h55.1
    exact ⟨hd.1, by simp [compileDet, evalDetExpr, hd.2,
      h11.2, h12.2, h13.2, h14.2, h15.2, h21.2, h22.2, h23.2, h24.2, h25.2,
      h31.2, h32.2, h33.2, h34.2, h35.2, h41.2, h42.2, h43.2, h44.2, h45.2,
      h51.2, h52.2, h53.2, h54.2, h55.2]⟩

/-- Zero-trust soundness theorem for FOLD packed-exponent determinant/polynomial verification. -/
theorem verifyDetExprZero_sound (env : Nat → Rat) (e : DetExpr)
    (h : verifyDetExprZero e = true) :
    evalDetExpr env e = 0 := by
  unfold verifyDetExprZero at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hb, he⟩
  have hLt : AllLt16 (exprBounds e) := (allLt16_iff _).mp hb
  have hc := evalDPoly_compileDet env (exprBounds e).length e hLt (Nat.le_refl _)
  have hnil : compileDet e = [] := List.isEmpty_iff.mp he
  rw [← hc.2, hnil, evalDPoly]

theorem verifyDetExprEq_sound (env : Nat → Rat) (lhs rhs : DetExpr)
    (h : verifyDetExprZero (.sub lhs rhs) = true) :
    evalDetExpr env lhs = evalDetExpr env rhs := by
  have hz := verifyDetExprZero_sound env (.sub lhs rhs) h
  simp only [evalDetExpr] at hz
  grind

end FoldLean.Det








