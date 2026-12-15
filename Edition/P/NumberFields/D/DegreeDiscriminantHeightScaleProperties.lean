/- Reading edition
Proves that the degree-discriminant scale is at least one, increases weakly with its
exponent, and recovers the field constant and height recursion.
-/

import P.NumberFields.P.PeriodHeightReductionCriteria

namespace ArithmeticCore.NumberFields.Constants2
open NumberField Module

private theorem log_root_discriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem one_le_one_add_log_finrank (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem heightScale_properties_hold : heightScaleProperties := by
  intro F _ _
  have hd := one_le_one_add_log_finrank F
  have hD : 1 ≤ 1 + logRootDiscriminant F := by linarith [log_root_discriminant_nonneg F]
  refine ⟨by simp [logDegreeDiscScale, fieldConstant2], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold logDegreeDiscScale
    linarith [one_le_pow₀ (n := B) hd]
  · unfold parameterBound4 logDegreeDiscScale
    ring
  · unfold logDegreeDiscScale
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end ArithmeticCore.NumberFields.Constants2
