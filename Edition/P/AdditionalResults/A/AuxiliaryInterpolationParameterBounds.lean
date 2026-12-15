/- Reading edition
Computes explicit powers of ℓ to select an odd interpolation parameter in the required
interval and verify the associated exponential counting inequality.
-/

import Mathlib
import P.AdditionalResults.A.AuxiliaryFunctionAnalyticReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace CyclicIsogenyBounds.PeriodMethod.PeriodData2

open CyclicIsogenyBounds.PeriodMethod

theorem rho_mul_order_div_lambda (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A.rho2 ℓ * Compat ℓ / A.lambdaVar ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.rho2, A.lambdaVar, Compat, leftKer]
  push_cast
  field_simp
  ring

theorem two_mul_rho_mul_order_div_lambda (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 * A.rho2 ℓ * Compat ℓ / A.lambdaVar ℓ = 4 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.rho2, A.lambdaVar, Compat, leftKer]
  push_cast
  field_simp
  ring

theorem three_mul_rho_mul_order_div_lambda (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    3 * A.rho2 ℓ * Compat ℓ / A.lambdaVar ℓ = 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.rho2, A.lambdaVar, Compat, leftKer]
  push_cast
  field_simp
  ring

theorem rho_mul_order (ℓ : ℕ) : A.rho2 ℓ * Compat ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := by
  simp only [A.rho2, Compat, leftKer]
  push_cast
  ring

end CyclicIsogenyBounds.PeriodMethod.PeriodData2

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.PeriodData2

theorem exists_odd_interpolation_parameter : CyclicIsogenyBounds.PeriodMethod.A.OddSampleCountExists := by
  intro ℓ hℓ
  have h1 : 1 ≤ ℓ := by omega
  refine ⟨2 * (2 * 10 ^ 5 * ℓ ^ 23) + 1, ⟨2 * 10 ^ 5 * ℓ ^ 23, rfl⟩, ?_, ?_⟩
  · rw [two_mul_rho_mul_order_div_lambda ℓ h1]
    push_cast
    linarith
  · rw [three_mul_rho_mul_order_div_lambda ℓ h1]
    push_cast
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by exact_mod_cast h1)
    nlinarith

theorem interpolation_counting_inequality : CyclicIsogenyBounds.PeriodMethod.A.SamplingBoxCountInequality := by
  intro ℓ n1 hℓ hn1
  have h1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hEllPos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  rw [three_mul_rho_mul_order_div_lambda ℓ h1] at hn1
  set q : ℝ := A.rho2 ℓ * Compat ℓ with hq
  have hQEq : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := rho_mul_order ℓ
  have hSixLeQ : 6 ≤ q := by
    rw [hQEq]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hbase : 4 * A.hSqLeCube ℓ / A.firstErrorBound ℓ = Real.exp (Real.log 4 + 7 / 2 * q) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), A.hSqLeCube, A.firstErrorBound, mul_div_assoc, ← Real.exp_sub]
    congr 2
    rw [hq]
    ring
  rw [hbase, ← Real.exp_nat_mul]
  have h2 : (2 : ℝ) ^ (Compat ℓ * leftKer ℓ ^ 4) = Real.exp ((Compat ℓ * leftKer ℓ ^ 4 : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, Real.exp_lt_exp]
  have hLogFourLeThree : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hLogTwo := Real.log_two_gt_d9
  have hT : ((Compat ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [Compat, leftKer]
    push_cast
    ring
  have hD : ((leftKer ℓ : ℕ) : ℝ) ^ 4 = (ℓ : ℝ) ^ 56 := by
    simp only [leftKer]
    push_cast
    ring
  push_cast
  rw [hT, hD]
  have hN1Nonneg : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hA : Real.log 4 + 7 / 2 * q ≤ 4 * q := by linarith
  have hLogFourNonneg : 0 ≤ Real.log 4 + 7 / 2 * q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  set L := (ℓ : ℝ) with hSlopeDef2
  have hLPowTwentyEightPos : 0 < L ^ 28 := by positivity
  have hLPowFiftyThreePos : 0 < L ^ 53 := by positivity
  have hLCubeLe : (46000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have key : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q) ≤
      (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) := by
    have hN1Le : (n1 : ℝ) ≤ 6 * 10 ^ 5 * L ^ 23 := by linarith
    have e1 : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) ≤ (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) :=
      mul_le_mul_of_nonneg_left hN1Le (by positivity)
    rw [← hQEq]
    calc (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q)
        ≤ ((4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23)) * (Real.log 4 + 7 / 2 * q) :=
          mul_le_mul_of_nonneg_right e1 hLogFourNonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  refine lt_of_le_of_lt key ?_
  have e2 : (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) =
      (2 * 10 ^ 5 * L ^ 28) * (192 * 10 ^ 10 * L ^ 53) := by ring
  have hFactor : 2 * 10 ^ 5 * L ^ 28 * L ^ 56 * Real.log 2 =
      (2 * 10 ^ 5 * L ^ 28) * (L ^ 53 * L ^ 3 * Real.log 2) := by ring
  rw [e2, hFactor]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : L ^ 53 * (46000 : ℝ) ^ 3 * 0.6931471803 ≤ L ^ 53 * L ^ 3 * Real.log 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hLCubeLe hLPowFiftyThreePos.le) hLogTwo.le (by norm_num) (by positivity)
  nlinarith

end CyclicIsogenyBounds.PeriodMethod
