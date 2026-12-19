import FoldLean.Core
import FoldLean.Q
import FoldLean.Proofs

namespace FoldLean

instance : Std.Associative (fun x y : Rat => x * y) := ⟨Rat.mul_assoc⟩
instance : Std.Commutative (fun x y : Rat => x * y) := ⟨Rat.mul_comm⟩
instance : Std.Associative (fun x y : Rat => x + y) := ⟨Rat.add_assoc⟩
instance : Std.Commutative (fun x y : Rat => x + y) := ⟨Rat.add_comm⟩

theorem rat_one_div (a : Rat) : (1 : Rat) / a = a⁻¹ := by
  rw [Rat.div_def, Rat.one_mul]

theorem rat_div_eq_mul_inv (a b : Rat) : a / b = a * b⁻¹ :=
  Rat.div_def a b

theorem rat_inv_mul (a b : Rat) : (a * b)⁻¹ = a⁻¹ * b⁻¹ :=
  Lean.Grind.Field.inv_mul a b

theorem rat_neg_one_mul (a : Rat) : (-1 : Rat) * a = -a := by
  grind

theorem rat_q_int_one (n : Nat) : ((Int.ofNat n : Int) : Rat) / ((0 + 1 : Nat) : Rat) = (n : Rat) := by
  have : ((Int.ofNat n : Int) : Rat) = (n : Rat) := by exact_mod_cast rfl
  rw [this]; grind

theorem rat_q_neg_int_one (n : Nat) : ((Int.negOfNat n : Int) : Rat) / ((0 + 1 : Nat) : Rat) = -(n : Rat) := by
  have : ((Int.negOfNat n : Int) : Rat) = -(n : Rat) := by exact_mod_cast rfl
  rw [this]; grind

theorem rat_q_int_inv_one (n : Nat) : ((Int.ofNat n : Int) : Rat) * (((0 + 1 : Nat) : Rat))⁻¹ = (n : Rat) := by
  have : ((Int.ofNat n : Int) : Rat) = (n : Rat) := by exact_mod_cast rfl
  rw [this]; grind

theorem rat_q_neg_int_inv_one (n : Nat) : ((Int.negOfNat n : Int) : Rat) * (((0 + 1 : Nat) : Rat))⁻¹ = -(n : Rat) := by
  have : ((Int.negOfNat n : Int) : Rat) = -(n : Rat) := by exact_mod_cast rfl
  rw [this]; grind

theorem rat_ofNat (n : Nat) : ((Int.ofNat n : Int) : Rat) = (n : Rat) := by
  exact_mod_cast rfl

theorem rat_negOfNat (n : Nat) : ((Int.negOfNat n : Int) : Rat) = -(n : Rat) := by
  exact_mod_cast rfl

theorem rat_natCast_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  exact_mod_cast rfl

theorem rat_q_zero_add_one : ((0 + 1 : Nat) : Rat) = 1 := rfl
theorem rat_natCast_one : ((1 : Nat) : Rat) = 1 := rfl
theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := Lean.Grind.Field.inv_one

theorem rat_div_one (a : Rat) : a / 1 = a := by
  rw [Rat.div_def, Lean.Grind.Field.inv_one, Rat.mul_one]

theorem rat_q_neg_div_one (n : Nat) : ((Int.negOfNat n : Int) : Rat) / 1 = -(n : Rat) := by
  have hcast : ((Int.negOfNat n : Int) : Rat) = -(n : Rat) := by exact_mod_cast rfl
  rw [hcast, rat_div_one]

theorem rat_q_pos_div_one (n : Nat) : ((Int.ofNat n : Int) : Rat) / 1 = (n : Rat) := by
  have hcast : ((Int.ofNat n : Int) : Rat) = (n : Rat) := by exact_mod_cast rfl
  rw [hcast, rat_div_one]

theorem rat_neg_add (a b : Rat) : -(a + b) = -a + -b := Rat.neg_add

theorem rat_neg_eq (a : Rat) : -a = (-1 : Rat) * a := by
  grind

theorem rat_sub_eq (a b : Rat) : a - b = a + (-1 : Rat) * b := by
  grind

theorem rat_pow_one (a : Rat) : a ^ 1 = a := by
  grind

theorem rat_pow_zero (a : Rat) : a ^ 0 = 1 := by
  grind

theorem rat_pow_succ_mul (a : Rat) (n : Nat) : a ^ (n + 1) = a ^ n * a :=
  Lean.Grind.Semiring.pow_succ a n

theorem rat_inv_pow (a : Rat) (n : Nat) : (a ^ n)⁻¹ = a⁻¹ ^ n :=
  Lean.Grind.Field.inv_pow a n

theorem rat_mul_one (a : Rat) : a * 1 = a := Rat.mul_one a
theorem rat_one_mul (a : Rat) : 1 * a = a := Rat.one_mul a
theorem rat_add_zero (a : Rat) : a + 0 = a := Rat.add_zero a
theorem rat_zero_add (a : Rat) : 0 + a = a := Rat.zero_add a

end FoldLean
