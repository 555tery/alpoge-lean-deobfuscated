/- Reading edition
Uses the logarithm of the field scaling factor and the assumed growth properties of the
height bound to establish the factorization parameter inequalities.
-/

import P.NumberFields.B.BalancedFactorizationStatements

open NumberField Module
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

namespace MainReduction5

theorem log_balance_constant_eq (F : Type) [Field F] [NumberField F] :
    Real.log (balanceConstant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold balanceConstant
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem balance_constant_pos (F : Type) [Field F] [NumberField F] : 0 < balanceConstant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold balanceConstant
  positivity

end MainReduction5

open MainReduction5 in
theorem factorization_bounds_of_height_bounds (h : heightRecursionProperties) : FactorizationParameterBounds := by
  intro F _ _ B k J hk hJBound
  obtain ⟨hb, hmono, -, hLow, -⟩ := h F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (extendedDegreeBound2 k) := Nat.cast_nonneg _
  have hq : (rescaledRuleBound B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (extendedDegreeBound2 k) + 1) := by
    simp only [rescaledRuleBound, extendedDegreeBound2]
    push_cast
    ring
  have hScaledBAddOneLeQ : 100 * ((B (extendedDegreeBound2 k) : ℝ) + 1) ≤ rescaledRuleBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (extendedDegreeBound2 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hScaledKLeQ : 100 * (k : ℝ) ≤ rescaledRuleBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hOneLeQ : 1 ≤ rescaledRuleBound B k := by
    have : (1 : ℝ) ≤ rescaledRuleBound B k := by linarith
    exact_mod_cast this
  have hLowAtOne := hLow (rescaledRuleBound B k) 1 hOneLeQ
  rw [pow_one] at hLowAtOne
  have hab : 0 ≤ Real.log (finrank ℚ F) * logRootDiscriminant F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤ (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    nlinarith
  have hQMulFieldTermLeJ : (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤ J := by
    linarith
  have hScaledFieldTermLe : 100 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
      (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJPos : 0 < J := by linarith
  have hμ := balance_constant_pos F
  have hFieldBound := log_balance_constant_eq F
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogNineLeEight : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * balanceConstant F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hLogProductBound : Real.log (9 * balanceConstant F) ≤ 9 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJPos, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hb
    unfold balanceConstant
    nlinarith
  · have hle : B (extendedDegreeBound2 k) ≤ rescaledRuleBound B k := by
      have : (B (extendedDegreeBound2 k) : ℝ) ≤ rescaledRuleBound B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (extendedDegreeBound2 k) : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
        (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
        (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
