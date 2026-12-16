import FoldLean.Core
import FoldLean.Q

namespace FoldLean

private theorem dot_zero (as : List Q) (xs : List Rat) (h : ∀ x ∈ as, qIsZero x = true) :
    evalAffine.dot as xs = 0 := by
  induction as generalizing xs with
  | nil => simp [evalAffine.dot]
  | cons a as ih =>
    have ha : qToRat a = 0 := qToRat_isZero (h a (by simp))
    have has : ∀ x ∈ as, qIsZero x = true := fun x hx => h x (by simp [hx])
    cases xs with
    | nil => simp [evalAffine.dot]
    | cons x xs =>
      simp [evalAffine.dot, ha, ih xs has]
      grind

theorem evalAffine_vecScale (s : Q) (v : List Q) (vars : List Rat) :
    evalAffine (vecScale s v) vars = qToRat s * evalAffine v vars := by
  cases v with
  | nil => simp [evalAffine, vecScale]
  | cons c ns =>
    simp only [evalAffine, vecScale, List.map_cons, qToRat_mul]
    have hdot : ∀ as xs, evalAffine.dot (as.map (qMul s ·)) xs = qToRat s * evalAffine.dot as xs := by
      intro as
      induction as with
      | nil => intro xs; simp [evalAffine.dot]
      | cons a as ih =>
        intro xs
        cases xs with
        | nil => simp [evalAffine.dot]
        | cons x xs =>
          simp only [List.map_cons, evalAffine.dot, ih, qToRat_mul]
          grind
    rw [hdot]
    grind

theorem evalAffine_vecAdd (v1 v2 : List Q) (vars : List Rat) :
    evalAffine (vecAdd v1 v2) vars = evalAffine v1 vars + evalAffine v2 vars := by
  have hdot : ∀ as bs xs,
      evalAffine.dot (vecAdd as bs) xs = evalAffine.dot as xs + evalAffine.dot bs xs := by
    intro as
    induction as with
    | nil =>
      intro bs xs
      cases bs <;> cases xs <;> (simp [vecAdd, evalAffine.dot]; try grind)
    | cons a as ih =>
      intro bs xs
      cases bs with
      | nil => cases xs <;> (simp [vecAdd, evalAffine.dot]; try grind)
      | cons b bs =>
        cases xs with
        | nil => simp [vecAdd, evalAffine.dot]; grind
        | cons x xs =>
          simp only [vecAdd, evalAffine.dot, ih, qToRat_add]
          grind
  cases v1 with
  | nil => cases v2 <;> (simp [vecAdd, evalAffine]; try grind)
  | cons c1 ns1 =>
    cases v2 with
    | nil => simp [vecAdd, evalAffine]; grind
    | cons c2 ns2 =>
      simp only [vecAdd, evalAffine, hdot, qToRat_add]
      grind

theorem checkConstVec_sound {v : List Q} {delta : Q}
    (h : checkConstVec v delta = true) (vars : List Rat) :
    evalAffine v vars = qToRat delta := by
  cases v with
  | nil =>
    simp [checkConstVec] at h
    simp [evalAffine, qToRat_isZero h]
  | cons c ns =>
    simp [checkConstVec] at h
    simp [evalAffine, qToRat_eq h.1, dot_zero ns vars (fun x hx => h.2 x.1 x.2 hx)]
    grind

theorem checkEqVec_sound {v1 v2 : List Q}
    (h : checkEqVec v1 v2 = true) (vars : List Rat) :
    evalAffine v1 vars = evalAffine v2 vars := by
  have hdot_eq : ∀ as bs xs, checkEqVec as bs = true →
      evalAffine.dot as xs = evalAffine.dot bs xs := by
    intro as
    induction as with
    | nil =>
      intro bs xs heq
      cases bs with
      | nil => simp [evalAffine.dot]
      | cons b bs =>
        simp [checkEqVec] at heq
        cases xs with
        | nil => simp [evalAffine.dot]
        | cons x xs => simp [evalAffine.dot, qToRat_isZero heq.1, dot_zero bs xs (fun y hy => heq.2 y.1 y.2 hy)]; grind
    | cons a as ih =>
      intro bs xs heq
      cases bs with
      | nil =>
        simp [checkEqVec] at heq
        cases xs with
        | nil => simp [evalAffine.dot]
        | cons x xs => simp [evalAffine.dot, qToRat_isZero heq.1, dot_zero as xs (fun y hy => heq.2 y.1 y.2 hy)]; grind
      | cons b bs =>
        simp [checkEqVec] at heq
        cases xs with
        | nil => simp [evalAffine.dot]
        | cons x xs => simp [evalAffine.dot, qToRat_eq heq.1, ih bs xs heq.2]
  cases v1 with
  | nil =>
    cases v2 with
    | nil => rfl
    | cons c2 ns2 =>
      simp [checkEqVec] at h
      simp [evalAffine, qToRat_isZero h.1, dot_zero ns2 vars (fun x hx => h.2 x.1 x.2 hx)]; grind
  | cons c1 ns1 =>
    cases v2 with
    | nil =>
      simp [checkEqVec] at h
      simp [evalAffine, qToRat_isZero h.1, dot_zero ns1 vars (fun x hx => h.2 x.1 x.2 hx)]; grind
    | cons c2 ns2 =>
      simp [checkEqVec] at h
      simp [evalAffine, qToRat_eq h.1, hdot_eq ns1 ns2 vars h.2]

def evalLinearComb (hs : List Rat) : List (Nat × Q) → Rat
  | [] => 0
  | (idx, lam) :: rest => qToRat lam * hs.getD idx 0 + evalLinearComb hs rest

theorem vecLinearComb_sound (H : List (List Q)) (circ : List (Nat × Q)) (vars : List Rat) :
    evalAffine (vecLinearComb H circ) vars = evalLinearComb (H.map (evalAffine · vars)) circ := by
  induction circ with
  | nil => simp [vecLinearComb, evalAffine, evalLinearComb]
  | cons p rest ih =>
    rcases p with ⟨idx, lam⟩
    simp only [vecLinearComb, evalAffine_vecAdd, evalAffine_vecScale, evalLinearComb, ih]
    by_cases hlt : idx < H.length
    · simp [List.getD_eq_getElem?_getD, hlt]
    · have hge : H.length ≤ idx := Nat.le_of_not_lt hlt
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, evalAffine]

theorem evalInvProd_decAt (hs : List Rat) (m : List Nat) (j : Nat)
    (hpos : m.getD j 0 > 0) (hnz : hs.getD j 0 ≠ 0) :
    hs.getD j 0 * evalInvProd hs m = evalInvProd hs (decAt m j) := by
  induction hs generalizing m j with
  | nil => simp [List.getD_eq_getElem?_getD] at hnz
  | cons h hs ih =>
    cases m with
    | nil => simp [List.getD_eq_getElem?_getD] at hpos
    | cons p ps =>
      cases j with
      | zero =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hpos hnz ⊢
        simp only [decAt, evalInvProd]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        subst hk
        rw [Nat.succ_sub_one, Lean.Grind.Semiring.pow_succ]
        have hmul : h * (h⁻¹ ^ k * h⁻¹) = h⁻¹ ^ k := by
          rw [Rat.mul_comm (h⁻¹ ^ k), ← Rat.mul_assoc, Rat.mul_inv_cancel h hnz, Rat.one_mul]
        grind
      | succ j =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hpos hnz ⊢
        simp only [decAt, evalInvProd]
        have ih_res := ih ps j hpos hnz
        simp only [List.getD_eq_getElem?_getD] at ih_res
        grind

theorem evalInvProd_incAt (hs : List Rat) (m : List Nat) (j : Nat)
    (hlt : j < hs.length) (hmlt : j < m.length) :
    (hs.getD j 0)⁻¹ * evalInvProd hs m = evalInvProd hs (incAt m j) := by
  induction hs generalizing m j with
  | nil => simp at hlt
  | cons h hs ih =>
    cases m with
    | nil => simp at hmlt
    | cons p ps =>
      cases j with
      | zero =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          incAt, evalInvProd, Lean.Grind.Semiring.pow_succ]
        grind
      | succ j =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, incAt, evalInvProd]
        have ih_res := ih ps j (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hmlt)
        simp only [List.getD_eq_getElem?_getD] at ih_res
        grind

theorem evalTerms_insertTerm (hs : List Rat) (m : List Nat) (c : Q)
    (ts : List (List Nat × Q)) :
    evalTerms hs (insertTerm m c ts) = qToRat c * evalInvProd hs m + evalTerms hs ts := by
  induction ts with
  | nil =>
    by_cases hc : qIsZero c
    · have : qToRat c = 0 := qToRat_isZero hc
      simp [insertTerm, hc, this, evalTerms]; grind
    · simp [insertTerm, hc, evalTerms]
  | cons head rest ih =>
    rcases head with ⟨m0, c0⟩
    simp only [insertTerm]
    by_cases heq : m == m0
    · have hm : m = m0 := eq_of_beq heq
      subst hm
      simp only [heq, ↓reduceIte]
      by_cases hc' : qIsZero (qAdd c0 c)
      · have hzero : qToRat c0 + qToRat c = 0 := by
          rw [← qToRat_add]; exact qToRat_isZero hc'
        simp only [hc', ↓reduceIte, evalTerms]
        grind
      · simp only [hc', Bool.false_eq_true, ↓reduceIte, evalTerms, qToRat_add]
        grind
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hhi : mHigher m m0
      · simp only [hhi, ↓reduceIte]
        by_cases hc : qIsZero c
        · have : qToRat c = 0 := qToRat_isZero hc
          simp [hc, this, evalTerms]; grind
        · simp [hc, evalTerms]
      · simp only [hhi, Bool.false_eq_true, ↓reduceIte, evalTerms, ih]
        grind

theorem applyMoveBChildren_sound (hs : List Rat) (m : List Nat) (c delta : Q)
    (hdel : qIsZero delta = false)
    (hm_len : m.length = hs.length)
    (circ : List (Nat × Q)) (acc : List (List Nat × Q))
    (hpos : checkPosAll m circ = true)
    (hnz : ∀ j : Nat, j < hs.length → hs.getD j 0 ≠ 0) :
    evalTerms hs (applyMoveBChildren m c delta circ acc) =
      qToRat c * (qToRat delta)⁻¹ * (evalLinearComb hs circ * evalInvProd hs m) + evalTerms hs acc := by
  induction circ generalizing acc with
  | nil =>
    simp [applyMoveBChildren, evalLinearComb]; grind
  | cons p rest ih =>
    rcases p with ⟨j, lam⟩
    simp only [checkPosAll, List.all_cons, Bool.and_eq_true] at hpos
    rcases hpos with ⟨hj_pos, hrest_pos⟩
    have hj_pos' : m.getD j 0 > 0 := by simpa using hj_pos
    simp only [applyMoveBChildren, evalLinearComb]
    rw [ih _ hrest_pos, evalTerms_insertTerm, qToRat_mul, qToRat_div lam delta hdel]
    by_cases hj_lt : j < hs.length
    · have hdec := evalInvProd_decAt hs m j hj_pos' (hnz j hj_lt)
      rw [← hdec]
      grind
    · have hm_lt : ¬ (j < m.length) := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hm_lt)] at hj_pos'

theorem applyMoveCChildren_sound (hs : List Rat) (m : List Nat) (c : Q) (jMax : Nat)
    (hjMax_lt : jMax < hs.length) (hm_len : m.length = hs.length)
    (circ : List (Nat × Q)) (acc : List (List Nat × Q))
    (hpos : checkPosAll m circ = true)
    (hnz : ∀ j : Nat, j < hs.length → hs.getD j 0 ≠ 0) :
    evalTerms hs (applyMoveCChildren m c jMax circ acc) =
      qToRat c * (hs.getD jMax 0)⁻¹ * (evalLinearComb hs circ * evalInvProd hs m) + evalTerms hs acc := by
  induction circ generalizing acc with
  | nil => simp [applyMoveCChildren, evalLinearComb]; grind
  | cons p rest ih =>
    rcases p with ⟨j, lam⟩
    simp only [checkPosAll, List.all_cons, Bool.and_eq_true] at hpos
    rcases hpos with ⟨hj_pos, hrest_pos⟩
    have hj_pos' : m.getD j 0 > 0 := by simpa using hj_pos
    simp only [applyMoveCChildren, evalLinearComb]
    rw [ih _ hrest_pos, evalTerms_insertTerm, qToRat_mul]
    have hdec_len : ∀ (l : List Nat) (k : Nat), (decAt l k).length = l.length := by
      intro l k
      induction l generalizing k with
      | nil => simp [decAt]
      | cons _ _ ihl => cases k <;> simp [decAt, ihl]
    have hinc := evalInvProd_incAt hs (decAt m j) jMax hjMax_lt (by rw [hdec_len, hm_len]; exact hjMax_lt)
    rw [← hinc]
    by_cases hj_lt : j < hs.length
    · have hdec := evalInvProd_decAt hs m j hj_pos' (hnz j hj_lt)
      rw [← hdec]
      grind
    · have hm_lt : ¬ (j < m.length) := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hm_lt)] at hj_pos'

private theorem decAt_len (l : List Nat) (k : Nat) : (decAt l k).length = l.length := by
  induction l generalizing k with
  | nil => simp [decAt]
  | cons _ _ ih => cases k <;> simp [decAt, ih]

private theorem incAt_len (l : List Nat) (k : Nat) : (incAt l k).length = l.length := by
  induction l generalizing k with
  | nil => simp [incAt]
  | cons _ _ ih => cases k <;> simp [incAt, ih]

private theorem insertTerm_all_len (len : Nat) (m : List Nat) (c : Q)
    (ts : List (List Nat × Q)) (hm : m.length = len)
    (hts : ∀ p ∈ ts, p.1.length = len) :
    ∀ p ∈ insertTerm m c ts, p.1.length = len := by
  induction ts with
  | nil =>
    intro p hp
    by_cases hc : qIsZero c
    · simp [insertTerm, hc] at hp
    · simp [insertTerm, hc] at hp; subst hp; exact hm
  | cons hd tl ih =>
    rcases hd with ⟨m0, c0⟩
    intro p hp
    have hm0 : m0.length = len := hts (m0, c0) (by simp)
    have htl : ∀ q ∈ tl, q.1.length = len := fun q hq => hts q (by simp [hq])
    simp only [insertTerm] at hp
    split at hp
    · split at hp
      · exact htl p hp
      · simp at hp; rcases hp with rfl | hp; exact hm0; exact htl p hp
    · split at hp
      · split at hp
        · simp at hp; rcases hp with rfl | hp; exact hm0; exact htl p hp
        · simp at hp; rcases hp with rfl | rfl | hp; exact hm; exact hm0; exact htl p hp
      · simp at hp; rcases hp with rfl | hp; exact hm0; exact ih htl p hp

private theorem applyMoveB_all_len (len : Nat) (m : List Nat) (c delta : Q)
    (circ : List (Nat × Q)) (acc : List (List Nat × Q))
    (hm : m.length = len) (hacc : ∀ p ∈ acc, p.1.length = len) :
    ∀ p ∈ applyMoveBChildren m c delta circ acc, p.1.length = len := by
  induction circ generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    exact insertTerm_all_len len _ _ acc (by rw [decAt_len, hm]) hacc

private theorem applyMoveC_all_len (len : Nat) (m : List Nat) (c : Q) (jMax : Nat)
    (circ : List (Nat × Q)) (acc : List (List Nat × Q))
    (hm : m.length = len) (hacc : ∀ p ∈ acc, p.1.length = len) :
    ∀ p ∈ applyMoveCChildren m c jMax circ acc, p.1.length = len := by
  induction circ generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    exact insertTerm_all_len len _ _ acc (by rw [incAt_len, decAt_len, hm]) hacc

theorem termsEq_sound (hs : List Rat) {t1 t2 : List (List Nat × Q)}
    (h : termsEq t1 t2 = true) : evalTerms hs t1 = evalTerms hs t2 := by
  induction t1 generalizing t2 with
  | nil => cases t2 <;> simp [termsEq] at h ⊢
  | cons hd1 tl1 ih =>
    cases t2 with
    | nil => simp [termsEq] at h
    | cons hd2 tl2 =>
      rcases hd1 with ⟨m1, c1⟩
      rcases hd2 with ⟨m2, c2⟩
      simp only [termsEq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hm, hc⟩, htl⟩
      subst hm
      simp only [evalTerms, qToRat_eq hc, ih htl]

theorem runSteps_sound (H : List (List Q)) (vars : List Rat)
    (steps : List FoldStep) (active done res : List (List Nat × Q))
    (hact_len : ∀ p ∈ active, p.1.length = H.length)
    (hnz : ∀ j : Nat, j < H.length → evalAffine (H.getD j []) vars ≠ 0)
    (hrun : runSteps H steps active done = some res) :
    evalTerms (H.map (evalAffine · vars)) active + evalTerms (H.map (evalAffine · vars)) done =
      evalTerms (H.map (evalAffine · vars)) res := by
  let hs := H.map (evalAffine · vars)
  change evalTerms hs active + evalTerms hs done = evalTerms hs res
  have hhs_len : hs.length = H.length := by simp [hs]
  have hhs_nz : ∀ j : Nat, j < hs.length → hs.getD j 0 ≠ 0 := by
    intro j hj
    have hj' : j < H.length := by simpa [hhs_len] using hj
    simpa [hs, List.getD_eq_getElem?_getD, hj'] using hnz j hj'
  induction steps generalizing active done with
  | nil =>
    cases active with
    | nil =>
      simp only [runSteps] at hrun
      injection hrun with hres
      subst hres
      simp [evalTerms]; grind
    | cons _ _ => simp [runSteps] at hrun
  | cons st rest ih =>
    cases active with
    | nil => simp [runSteps] at hrun
    | cons hd tl =>
      rcases hd with ⟨m, c⟩
      have hm_len : m.length = H.length := hact_len (m, c) (by simp)
      have htl_len : ∀ p ∈ tl, p.1.length = H.length := fun p hp => hact_len p (by simp [hp])
      cases st with
      | keep =>
        simp only [runSteps] at hrun
        have hstep := ih tl ((m, c) :: done) htl_len hrun
        rw [← hstep]
        simp only [evalTerms]
        grind
      | moveB circ delta =>
        simp only [runSteps] at hrun
        split at hrun; · contradiction
        split at hrun; · contradiction
        split at hrun; · contradiction
        rename_i hdel_nz hpos_neg hlin_neg
        have hdel0 : qIsZero delta = false := by
          cases h : qIsZero delta
          · rfl
          · exfalso; exact hdel_nz h
        have hdel : qToRat delta ≠ 0 := by
          intro hz
          simp only [qToRat, Rat.div_def] at hz
          have hdnz : ((delta.2 + 1 : Nat) : Rat) ≠ 0 := by
            intro h0
            have : ((delta.2 + 1 : Nat) : Int) = 0 := by exact_mod_cast h0
            omega
          have hnum0 : (delta.1 : Rat) = 0 := by
            have := congrArg (· * ((delta.2 + 1 : Nat) : Rat)) hz
            grind
          have hi0 : delta.1 = 0 := by exact_mod_cast hnum0
          simp [qIsZero, hi0] at hdel0
        have hpos : checkPosAll m circ = true := by simpa using hpos_neg
        have hlin : checkConstVec (vecLinearComb H circ) delta = true := by simpa using hlin_neg
        have hcomb : evalLinearComb hs circ = qToRat delta := by
          rw [← vecLinearComb_sound H circ vars]
          exact checkConstVec_sound hlin vars
        have hact' : ∀ p ∈ applyMoveBChildren m c delta circ tl, p.1.length = H.length :=
          applyMoveB_all_len H.length m c delta circ tl hm_len htl_len
        have hstep := ih _ done hact' hrun
        rw [← hstep, applyMoveBChildren_sound hs m c delta hdel0 (by simpa [hhs_len] using hm_len) circ tl hpos hhs_nz, hcomb]
        simp only [evalTerms]
        have hcancel : (qToRat delta)⁻¹ * qToRat delta = 1 := Rat.inv_mul_cancel _ hdel
        grind
      | moveC circRest jMax =>
        simp only [runSteps] at hrun
        split at hrun; · contradiction
        split at hrun; · contradiction
        split at hrun; · contradiction
        rename_i hj_neg hpos_neg hlin_neg
        have hj_lt : jMax < H.length := by simpa using hj_neg
        have hpos : checkPosAll m circRest = true := by simpa using hpos_neg
        have hlin : checkEqVec (vecLinearComb H circRest) (H.getD jMax []) = true := by simpa using hlin_neg
        have hcomb : evalLinearComb hs circRest = hs.getD jMax 0 := by
          rw [← vecLinearComb_sound H circRest vars, checkEqVec_sound hlin vars]
          simp [hs, List.getD_eq_getElem?_getD, hj_lt]
        have hact' : ∀ p ∈ applyMoveCChildren m c jMax circRest tl, p.1.length = H.length :=
          applyMoveC_all_len H.length m c jMax circRest tl hm_len htl_len
        have hstep := ih _ done hact' hrun
        have hjMax_hs : jMax < hs.length := by simpa [hhs_len] using hj_lt
        rw [← hstep, applyMoveCChildren_sound hs m c jMax hjMax_hs (by simpa [hhs_len] using hm_len) circRest tl hpos hhs_nz, hcomb]
        simp only [evalTerms]
        have hj_nz : hs.getD jMax 0 ≠ 0 := hhs_nz jMax hjMax_hs
        have hcancel : (hs.getD jMax 0)⁻¹ * hs.getD jMax 0 = 1 := Rat.inv_mul_cancel _ hj_nz
        grind

theorem fold_dag_sound (H : List (List Q)) (vars : List Rat)
    (initM : List Nat) (steps : List FoldStep) (target : List (List Nat × Q))
    (hinit : initM.length = H.length)
    (hnz : ∀ j : Nat, j < H.length → evalAffine (H.getD j []) vars ≠ 0)
    (hver : verifyFoldDag H initM steps target = true) :
    evalInvProd (H.map (evalAffine · vars)) initM =
      evalTerms (H.map (evalAffine · vars)) target := by
  unfold verifyFoldDag at hver
  cases hrun : runSteps H steps [(initM, qOne)] [] with
  | none => simp [hrun] at hver
  | some res =>
    simp [hrun] at hver
    have hact : ∀ p ∈ [(initM, qOne)], p.1.length = H.length := by
      intro p hp; simp at hp; subst hp; exact hinit
    have h := runSteps_sound H vars steps [(initM, qOne)] [] res hact hnz hrun
    rw [termsEq_sound _ hver] at h
    simp only [evalTerms, qToRat_one] at h
    grind

end FoldLean
