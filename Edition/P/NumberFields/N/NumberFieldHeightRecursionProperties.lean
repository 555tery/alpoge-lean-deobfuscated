/- Reading edition
Uses nonnegativity of the logarithmic root discriminant and the logarithm of the field
degree to establish monotonicity, lower bounds and scaling for the height recursion.
-/

import P.NumberFields.U.UniformHeightAndBinaryFormRadicals

namespace ArithmeticCore.NumberFields
open NumberField Module

theorem log_root_discriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem one_le_one_add_log_degree (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem height_recursion_properties : heightRecursionProperties := by
  intro F _ _
  have h1 := one_le_one_add_log_degree F
  have h0 := log_root_discriminant_nonneg F
  unfold heightRecursion
  refine ⟨h0, fun B B' h => by gcongr, fun B => ?_, fun B c hc => by gcongr, fun B c => ?_⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [one_le_pow₀ (n := B) h1])
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have := Nat.le_mul_of_pos_left B hc
      rw [Nat.cast_mul, mul_assoc]
      gcongr

end ArithmeticCore.NumberFields
