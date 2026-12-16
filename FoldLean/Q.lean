import FoldLean.Core

namespace FoldLean

private theorem qDen_ne_zero (n : Nat) : ((n + 1 : Nat) : Rat) ≠ 0 := by
  intro h
  have h0 : ((n + 1 : Nat) : Int) = 0 := by exact_mod_cast h
  omega

theorem qToRat_one : qToRat qOne = 1 := by
  simp [qToRat, qOne]; grind

theorem qToRat_isZero {a : Q} (h : qIsZero a = true) : qToRat a = 0 := by
  simp only [qIsZero, beq_iff_eq] at h
  simp [qToRat, h]; grind

theorem qToRat_eq {a b : Q} (h : qEq a b = true) : qToRat a = qToRat b := by
  simp only [qEq, beq_iff_eq] at h
  have ha : ((a.2 + 1 : Nat) : Rat) ≠ 0 := qDen_ne_zero a.2
  have hb : ((b.2 + 1 : Nat) : Rat) ≠ 0 := qDen_ne_zero b.2
  have hrat : (a.1 : Rat) * ((b.2 + 1 : Nat) : Rat) = (b.1 : Rat) * ((a.2 + 1 : Nat) : Rat) := by
    exact_mod_cast h
  simp only [qToRat]
  rw [Rat.div_def, Rat.div_def]
  have := congrArg (· * (((a.2 + 1 : Nat) : Rat)⁻¹ * ((b.2 + 1 : Nat) : Rat)⁻¹)) hrat
  grind

theorem qToRat_add (a b : Q) : qToRat (qAdd a b) = qToRat a + qToRat b := by
  have ha : ((a.2 + 1 : Nat) : Rat) ≠ 0 := qDen_ne_zero a.2
  have hb : ((b.2 + 1 : Nat) : Rat) ≠ 0 := qDen_ne_zero b.2
  simp only [qAdd]
  split
  · rename_i heq
    have hd : a.2 = b.2 := eq_of_beq heq
    have hadd : ((a.1 + b.1 : Int) : Rat) = (a.1 : Rat) + (b.1 : Rat) := by exact_mod_cast rfl
    simp only [qToRat, hd, hadd]
    grind
  · have hmul : 1 ≤ (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hpos : (a.2 + 1) * (b.2 + 1) - 1 + 1 = (a.2 + 1) * (b.2 + 1) := by omega
    have hnum : ((a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int) : Int) : Rat) =
        (a.1 : Rat) * ((b.2 + 1 : Nat) : Rat) + (b.1 : Rat) * ((a.2 + 1 : Nat) : Rat) := by
      exact_mod_cast rfl
    have hden : (((a.2 + 1) * (b.2 + 1) : Nat) : Rat) = ((a.2 + 1 : Nat) : Rat) * ((b.2 + 1 : Nat) : Rat) := by
      exact_mod_cast rfl
    simp only [qToRat, hpos, hnum, hden]
    grind

theorem qToRat_mul (a b : Q) : qToRat (qMul a b) = qToRat a * qToRat b := by
  have ha : ((a.2 + 1 : Nat) : Rat) ≠ 0 := qDen_ne_zero a.2
  have hb : ((b.2 + 1 : Nat) : Rat) ≠ 0 := qDen_ne_zero b.2
  simp only [qMul]
  split
  · rename_i hz
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with h1 | h2
    · simp [qToRat, h1]; grind
    · simp [qToRat, h2]; grind
  · split
    · rename_i h1s
      simp only [Bool.and_eq_true, beq_iff_eq] at h1s
      have hnum : ((a.1 * b.1 : Int) : Rat) = (a.1 : Rat) * (b.1 : Rat) := by exact_mod_cast rfl
      simp [qToRat, h1s.1, h1s.2, hnum]; grind
    · have hmul : 1 ≤ (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hpos : (a.2 + 1) * (b.2 + 1) - 1 + 1 = (a.2 + 1) * (b.2 + 1) := by omega
      have hnum : ((a.1 * b.1 : Int) : Rat) = (a.1 : Rat) * (b.1 : Rat) := by exact_mod_cast rfl
      have hden : (((a.2 + 1) * (b.2 + 1) : Nat) : Rat) = ((a.2 + 1 : Nat) : Rat) * ((b.2 + 1 : Nat) : Rat) := by
        exact_mod_cast rfl
      simp only [qToRat, hpos, hnum, hden]
      grind

theorem qToRat_div (a b : Q) (hb0 : qIsZero b = false) :
    qToRat (qDiv a b) = qToRat a * (qToRat b)⁻¹ := by
  have hbnz : b.1 ≠ 0 := by simpa [qIsZero] using hb0
  have ha : ((a.2 + 1 : Nat) : Rat) ≠ 0 := qDen_ne_zero a.2
  have hb : ((b.2 + 1 : Nat) : Rat) ≠ 0 := qDen_ne_zero b.2
  have hb1 : (b.1 : Rat) ≠ 0 := by exact_mod_cast hbnz
  simp only [qDiv, show (b.1 == 0) = false from by simpa using hbnz, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hpos_b
    have hgt : 0 < b.1.natAbs := Int.natAbs_pos.mpr hbnz
    have hmul : 1 ≤ (a.2 + 1) * b.1.natAbs := Nat.mul_pos (Nat.succ_pos _) hgt
    have hden : (a.2 + 1) * b.1.natAbs - 1 + 1 = (a.2 + 1) * b.1.natAbs := by omega
    have hnum : ((a.1 * ((b.2 + 1 : Nat) : Int) : Int) : Rat) = (a.1 : Rat) * ((b.2 + 1 : Nat) : Rat) := by
      exact_mod_cast rfl
    have hden_r : (((a.2 + 1) * b.1.natAbs : Nat) : Rat) = ((a.2 + 1 : Nat) : Rat) * (b.1 : Rat) := by
      have : ((a.2 + 1 : Nat) : Int) * (b.1.natAbs : Int) = ((a.2 + 1 : Nat) : Int) * b.1 := by
        have : (b.1.natAbs : Int) = b.1 := by omega
        rw [this]
      exact_mod_cast this
    simp only [qToRat, hden, hnum, hden_r]
    grind
  · rename_i hneg_b
    have hlt : b.1 < 0 := by omega
    have hgt : 0 < b.1.natAbs := Int.natAbs_pos.mpr hbnz
    have hmul : 1 ≤ (a.2 + 1) * b.1.natAbs := Nat.mul_pos (Nat.succ_pos _) hgt
    have hden : (a.2 + 1) * b.1.natAbs - 1 + 1 = (a.2 + 1) * b.1.natAbs := by omega
    have hnum : ((-(a.1 * ((b.2 + 1 : Nat) : Int)) : Int) : Rat) = -((a.1 : Rat) * ((b.2 + 1 : Nat) : Rat)) := by
      exact_mod_cast rfl
    have hden_r : (((a.2 + 1) * b.1.natAbs : Nat) : Rat) = ((a.2 + 1 : Nat) : Rat) * (-(b.1 : Rat)) := by
      have : ((a.2 + 1 : Nat) : Int) * (b.1.natAbs : Int) = ((a.2 + 1 : Nat) : Int) * (-b.1) := by
        have : (b.1.natAbs : Int) = -b.1 := by omega
        rw [this]
      exact_mod_cast this
    simp only [qToRat, hden, hnum, hden_r]
    grind

end FoldLean
