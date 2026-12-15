/- Reading edition
Expands the logarithm of the explicit window threshold and proves two lower bounds
involving the degree, coefficient height and radical height parameter.
-/

module
public import P.Arithmetic.E.ExplicitWindowCountingDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

namespace WindowThresholdLogBounds

theorem log_window_threshold_eq (r H A : ℕ) :
    Real.log (windowThreshold r H A) =
      (16 * r * (A + 1) : ℝ) * (Real.log 3 + Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)) := by
  have hP : (((r + 1) * (H + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast : ((windowThreshold r H A : ℕ) : ℝ) =
      (3 * (((r + 1) * (H + 1) : ℕ) : ℝ)) ^ (16 * r * (A + 1)) := by
    simp only [windowThreshold]
    push_cast
    ring
  rw [hcast, Real.log_pow, Real.log_mul (by norm_num) hP]
  push_cast
  ring

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem log_degree_height_product_nonneg (r H : ℕ) : 0 ≤ Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) := by
  apply Real.log_nonneg
  have : (1 : ℕ) ≤ (r + 1) * (H + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast this

end WindowThresholdLogBounds

open WindowThresholdLogBounds in
theorem window_threshold_log_bounds : WindowThresholdLogBounds := by
  intro r H A hr
  rw [log_window_threshold_eq]
  have h3 := one_lt_log_three
  have hP := log_degree_height_product_nonneg r H
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : (0 : ℝ) ≤ A := by positivity
  set hCoordBounds := Real.log 3
  set productCompat := Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)
  set L2 := Real.log 2
  constructor
  · nlinarith [mul_nonneg hA hP, mul_nonneg (mul_nonneg hA hP) (sub_nonneg.mpr hr'),
      mul_nonneg hA (sub_nonneg.mpr hr'), mul_le_mul_of_nonneg_left h3.le (mul_nonneg (by linarith : (0:ℝ) ≤ r) hA),
      mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ 0.7 - L2),
      mul_pos (by linarith : (0:ℝ) < r) (by linarith : (0:ℝ) < hCoordBounds)]
  · nlinarith [mul_nonneg hP (sub_nonneg.mpr hr'), mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r))
      (by linarith : (0:ℝ) ≤ hCoordBounds + productCompat),
      mul_le_mul_of_nonneg_left h3.le (by linarith : (0:ℝ) ≤ r)]

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
