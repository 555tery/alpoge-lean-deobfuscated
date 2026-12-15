/- Reading edition
Bounds combined logarithmic error terms by the height threshold and applies homogeneous
evaluation and integral size hypotheses to the sheared form estimate.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

namespace ValueBoundsFromEvalAndSize

theorem one_le_lD2 (F : Type) [Field F] [NumberField F] : 1 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h
  unfold onePlusLogAbsDiscriminant
  linarith

theorem error_coeff_le_heightThreshold (d q r : ℕ) (hd : 1 ≤ d) :
    3 * q * (d + q + 1) + 3 * q + r * d + 1 ≤ factorizationConstant d q r := by
  have h1 : 3 * q * (d + q + 1) + 3 * q + 1 ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have hq : q + 1 ≤ (q + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hn : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have : (q + 1) * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := Nat.mul_le_mul hq hn
    nlinarith
  have h2 : r * d ≤ 100 * d * (r + 1) ^ 4 := by
    have : r ≤ (r + 1) ^ 4 := le_trans (Nat.le_succ r) (Nat.le_self_pow (by norm_num) _)
    nlinarith
  unfold factorizationConstant
  omega

theorem height_error_le_factorization_constant_mul (d q r : ℕ) (hd : 1 ≤ d) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    B + q * Real.log (2 * (d + q + 1)) + 2 * Real.log (q + 1) + q * (L + Real.log (d + q + 1)) + r * d * L ≤
      factorizationConstant d q r * (L + B) := by
  have hn : (0 : ℝ) < d + q + 1 := by positivity
  have l1 : Real.log (2 * (d + q + 1)) ≤ 2 * (d + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (d + q + 1)); linarith
  have routing_lower_bound : Real.log (d + q + 1) ≤ d + q + 1 := by
    have := Real.log_le_sub_one_of_pos hn; linarith
  have routing_index_count_le_two_pow_T : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q + 1); linarith
  have hN : ((3 * q * (d + q + 1) + 3 * q + r * d + 1 : ℕ) : ℝ) ≤ factorizationConstant d q r := by
    exact_mod_cast error_coeff_le_heightThreshold d q r hd
  push_cast at hN
  have hq : (0 : ℝ) ≤ q := by positivity
  have hr : (0 : ℝ) ≤ r := by positivity
  have hDegreeLe : (0 : ℝ) ≤ d := by positivity
  have e1 : q * Real.log (2 * (d + q + 1)) ≤ q * (2 * (d + q + 1)) := mul_le_mul_of_nonneg_left l1 hq
  have e2 : q * Real.log (d + q + 1) ≤ q * (d + q + 1) := mul_le_mul_of_nonneg_left routing_lower_bound hq
  have e3 : (3 * q * (d + q + 1) + 3 * q : ℝ) ≤ (3 * q * (d + q + 1) + 3 * q) * L := by
    have : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q := by positivity
    nlinarith
  have hP : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q + r * d := by positivity
  have hEstimate12 : (1 : ℝ) * B ≤ factorizationConstant d q r * B := by
    apply mul_le_mul_of_nonneg_right _ hB; linarith
  have hRelBound : (3 * q * (d + q + 1) + 3 * q + r * d : ℝ) * L ≤ factorizationConstant d q r * L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
  nlinarith

end ValueBoundsFromEvalAndSize

open ValueBoundsFromEvalAndSize in
theorem sheared_error_bound_of_logHouse : ValueBoundsFromEvalAndSize := by
  intro rational_function_bound hHC F _ _ q r G B a b R hq hr hB hR _
  have hBasicBound : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast hBasicBound
  have hL := one_le_lD2 F
  have hy := hR.ySpec
  obtain ⟨hNBound, hNLeMul⟩ := (hHC F (R.value2 G) 0).2.2.2.2.2.1 hy
  have hLogTwo : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hLogQBound : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hLogN2 : 0 ≤ Real.log ((finrank ℚ F : ℝ) + q + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hB' : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + Real.log (q + 1) := by positivity
  have hVal2 := rational_function_bound F q (R.tripleForm G) _ R.num R.den hR.baseData20 hB' hR.coeff
  have hmax : max (logHouse R.num) (logHouse R.den) ≤
      StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F + Real.log ((finrank ℚ F : ℝ) + q + 1) :=
    max_le hR.numLogLe (by linarith [hR.denLogLe])
  have hqScale : (0 : ℝ) ≤ q := by positivity
  have hyperfilter_le_atTop2 : logHouse (R.value2 G) ≤ q * StatementData.ht ((a : F) / b) +
      (B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
        q * (onePlusLogAbsDiscriminant F + Real.log ((finrank ℚ F : ℝ) + q + 1))) := by
    have := mul_le_mul_of_nonneg_left hmax hqScale
    have hWitness : logHouse (R.value2 G) ≤ _ := hVal2
    nlinarith
  have hSumLe := height_error_le_factorization_constant_mul (finrank ℚ F) q r hBasicBound (onePlusLogAbsDiscriminant F) B hL hB
  have hA : logNorm2 (R.value2 G) / finrank ℚ F ≤ logHouse (R.value2 G) := by
    rw [div_le_iff₀ hd]; linarith
  have hrPos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hLDBound : (r : ℝ) * onePlusLogAbsDiscriminant F ≤ r * finrank ℚ F * onePlusLogAbsDiscriminant F := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast hBasicBound
    have : (0 : ℝ) ≤ r * onePlusLogAbsDiscriminant F := by positivity
    nlinarith
  have hpos : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
      q * (onePlusLogAbsDiscriminant F + Real.log ((finrank ℚ F : ℝ) + q + 1)) := by
    have : 0 ≤ onePlusLogAbsDiscriminant F := by linarith
    positivity
  have hRankMulNonneg2 : (0 : ℝ) ≤ r * finrank ℚ F * onePlusLogAbsDiscriminant F := by
    have : 0 ≤ onePlusLogAbsDiscriminant F := by linarith
    positivity
  refine ⟨div_nonneg hNBound hd.le, by linarith, ?_, ?_⟩
  · calc logHouse R.beta
        ≤ (logHouse (R.value2 G) - logNorm2 (R.value2 G) / finrank ℚ F) / r + finrank ℚ F * onePlusLogAbsDiscriminant F := hR.betaLogLe2
      _ = (logHouse (R.value2 G) - logNorm2 (R.value2 G) / finrank ℚ F + r * (finrank ℚ F * onePlusLogAbsDiscriminant F)) / r := by
        rw [add_div _ (r * _ : ℝ), mul_div_cancel_left₀ _ hrPos.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right hrPos).mpr (by linarith)
  · linarith [hR.zetaLogLe]

end ArithmeticCore.Gadget
