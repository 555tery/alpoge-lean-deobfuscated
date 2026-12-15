/- Reading edition
Combines the estimate log(2n²2ⁿ) ≤ 2n + 1 with discriminant nonnegativity to bound a
number field expression quadratically in m + 1 for 0 < n ≤ m.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

namespace ArithmeticCore.FixedDegree2
open NumberField Module

private lemma log_abs_discr_nonneg37 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma log_two_mul_sq_mul_pow_le {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogLe : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have hLogExpand : Real.log (2 * n * n * 2 ^ n) = Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [hLogExpand]
  nlinarith

theorem discriminant_log_quadratic_bound : DiscriminantErrorBound := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with hdDef
  set logDisc : ℝ := Real.log |(NumberField.discr F : ℝ)| with hLD
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [hdDef]; exact_mod_cast this
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ logDisc := log_abs_discr_nonneg37 F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hBase := log_two_mul_sq_mul_pow_le hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left hBase (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * logDisc ≤ 2 * ((m : ℝ) + 1) ^ 2 * logDisc :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * ArithmeticCore.NumberFields.fieldConstant2 F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * logDisc := by
    simp only [ArithmeticCore.NumberFields.fieldConstant2, ArithmeticCore.NumberFields.logRootDiscriminant]
    rw [← hdDef, ← hLD]
    field_simp
  rw [hrhs]
  linarith

end ArithmeticCore.FixedDegree2
