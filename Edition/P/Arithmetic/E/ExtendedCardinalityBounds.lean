/- Reading edition
Proves that the extended index type, relation index type, slot count and parameters n and
s are all bounded by the constant 1000·k⁸ when the base cardinalities are at most k.
-/

import P.Arithmetic.E.ExtendedSetupSpecifications

namespace ArithmeticCore.E.PositivelyHomogeneous

theorem cardinality_bounds : CardinalityBounds := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have hKSqLeKEighth : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have hCardMulLe : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [hSecondCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end ArithmeticCore.E.PositivelyHomogeneous
