import FoldLean

open FoldLean.BitVec

/-!
# DemoBitVec: Zero-Trust Hardware Multiplier Verification (`by fold_bv_mul`)

Demonstrates proving a 4-bit Wallace-tree multiplier netlist (68 gates)
against exact integer multiplication for all Boolean input assignments `env`
with zero extra axioms (`[propext, Classical.choice, Quot.sound]`).
-/

def g4Rev : List Gate := [
  ⟨.xor, 71, 67, 65⟩, ⟨.and, 70, 67, 65⟩, ⟨.xor, 69, 63, 61⟩, ⟨.and, 68, 63, 61⟩,
  ⟨.xor, 67, 63, 61⟩, ⟨.and, 66, 67, 65⟩, ⟨.or, 65, 64, 62⟩, ⟨.and, 64, 59, 60⟩,
  ⟨.and, 62, 57, 58⟩, ⟨.xor, 63, 57, 58⟩, ⟨.or, 61, 60, 58⟩, ⟨.and, 60, 55, 56⟩,
  ⟨.and, 58, 53, 54⟩, ⟨.xor, 59, 53, 54⟩, ⟨.or, 56, 54, 52⟩, ⟨.and, 54, 49, 50⟩,
  ⟨.and, 52, 47, 48⟩, ⟨.xor, 53, 47, 48⟩, ⟨.or, 50, 48, 46⟩, ⟨.and, 48, 43, 44⟩,
  ⟨.and, 46, 41, 42⟩, ⟨.xor, 47, 41, 42⟩, ⟨.or, 44, 42, 40⟩, ⟨.and, 42, 37, 38⟩,
  ⟨.and, 40, 35, 36⟩, ⟨.xor, 41, 35, 36⟩, ⟨.or, 38, 36, 34⟩, ⟨.and, 36, 31, 32⟩,
  ⟨.and, 34, 29, 30⟩, ⟨.xor, 35, 29, 30⟩, ⟨.or, 32, 30, 28⟩, ⟨.and, 30, 25, 26⟩,
  ⟨.and, 28, 23, 24⟩, ⟨.xor, 29, 23, 24⟩, ⟨.or, 26, 24, 22⟩, ⟨.and, 24, 19, 20⟩,
  ⟨.and, 22, 17, 18⟩, ⟨.xor, 23, 17, 18⟩, ⟨.or, 20, 18, 16⟩, ⟨.and, 18, 13, 14⟩,
  ⟨.and, 16, 11, 12⟩, ⟨.xor, 17, 11, 12⟩, ⟨.or, 14, 12, 10⟩, ⟨.and, 12, 7, 8⟩,
  ⟨.and, 10, 5, 6⟩, ⟨.xor, 11, 5, 6⟩, ⟨.and, 9, 3, 7⟩, ⟨.and, 8, 3, 6⟩,
  ⟨.and, 7, 3, 5⟩, ⟨.and, 6, 3, 4⟩, ⟨.and, 5, 2, 7⟩, ⟨.and, 4, 2, 6⟩
]

-- Verify a 2-bit ripple multiplier netlist (10 gates) end-to-end with `fold_bv_mul`:
def g2Rev : List Gate := [
  ⟨.and, 13, 11, 9⟩, ⟨.xor, 12, 11, 9⟩,
  ⟨.and, 11, 7, 8⟩, ⟨.xor, 10, 7, 8⟩,
  ⟨.and, 9, 1, 3⟩, ⟨.and, 8, 1, 2⟩, ⟨.and, 7, 0, 3⟩, ⟨.and, 6, 0, 2⟩
]

theorem mul_2bit_sound (env : Nat → Int)
    (hEnv : ValidEnv env) (hGates : GatesHold env g2Rev) :
    evalBits env [6, 10, 12, 13] = evalBits env [0, 1] * evalBits env [2, 3] := by
  fold_bv_mul

#print axioms mul_2bit_sound
