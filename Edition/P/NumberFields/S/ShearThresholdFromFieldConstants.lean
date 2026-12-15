/- Reading edition
Derives the shear threshold bound from number field constant estimates using an explicit
fifth power bound for 2 + log(q + 1).
-/

import P.NumberFields.I.IntegralCoordinatesAndWittGraphData

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.NumberFields

namespace ShearThresholdBound

private lemma two_add_log_le_scaled_fifth_power (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLogBound28 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end ShearThresholdBound

theorem shear_threshold_of_constant_bounds (hC : NumberFieldConstantBounds) : ShearThresholdBound := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, hLogBound28⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hLogNonneg : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := ShearThresholdBound.two_add_log_le_scaled_fifth_power q r hr
  have hLogMul : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      fieldComplexity F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold fieldComplexity
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have hMulLe : fieldComplexity F * (2 + Real.log ((q : ℝ) + 1)) ≤ fieldComplexity F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : fieldComplexity F * (100 * ((q : ℝ) + r) ^ 5) ≤ heightThreshold7 q r F H := by
    unfold heightThreshold7
    rw [show (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) = fieldComplexity F from rfl]
    nlinarith
  exact (hLogBound28 q).trans (hLogMul.trans (hMulLe.trans step3))

end ArithmeticCore.NumberFields.CoordDual.Data2
