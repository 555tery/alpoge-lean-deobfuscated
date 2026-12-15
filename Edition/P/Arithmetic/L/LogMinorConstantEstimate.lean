/- Reading edition
Bounds the logarithm of the minor constant by an explicit natural number expression, using
log x ≤ x − 1 style estimates on its factors.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound

private theorem log_row_support_count_le (r n : ℕ) : Real.log (minorSizeBound r n) ≤ r * ((rowDegreeBound r n : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (rowDegreeBound r n : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos h0
  unfold minorSizeBound
  push_cast
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)

private theorem log_coeff_factor_le (r n : ℕ) (hn : 1 ≤ n) (hr : r + 1 ≤ n) :
    Real.log (((n + 1) ^ r * coeffBound4 n : ℕ) : ℝ) ≤ 2 * n * (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  have ha := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by positivity)
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  unfold coeffBound4
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem log_minor_constant_bound_holds : LogMinorConstantBound := by
  intro r n hn hr
  have hR : (1 : ℝ) ≤ minorSizeBound r n := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hK : (1 : ℝ) ≤ (((n + 1) ^ r * coeffBound4 n : ℕ) : ℝ) := by
    have : 1 ≤ (n + 1) ^ r * coeffBound4 n :=
      Nat.one_le_iff_ne_zero.mpr (by unfold coeffBound4; positivity)
    exact_mod_cast this
  have hReal := log_row_support_count_le r n
  have hLMem2 := log_coeff_factor_le r n hn hr
  have hLogBound3 : 0 ≤ Real.log (minorSizeBound r n) := Real.log_nonneg hR
  unfold minorConstant
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  set K : ℝ := (((n + 1) ^ r * coeffBound4 n : ℕ) : ℝ)
  have h1 : (minorSizeBound r n : ℝ) * Real.log (minorSizeBound r n) ≤ minorSizeBound r n * (r * ((rowDegreeBound r n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hReal (by positivity)
  have h2 : ((r * degreeBound13 r n * minorSizeBound r n : ℕ) : ℝ) * Real.log K ≤
      ((r * degreeBound13 r n * minorSizeBound r n : ℕ) : ℝ) * (2 * n * (n + 1)) :=
    mul_le_mul_of_nonneg_left hLMem2 (by positivity)
  push_cast at h1 h2 ⊢
  linarith

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
