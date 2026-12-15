/- Reading edition
Computes the hyperbolic displacement of 3i/2 under SL2(ℤ), identifies its stabilizer as
±1, and bounds displacement using matrix entries.
-/

module
public import P.AdditionalResults.U.UpperHalfPlaneNormComparisonData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private lemma normComparisonCenter_re : normComparisonCenter.re = 0 := by simp [normComparisonCenter, UpperHalfPlane.re]

private lemma normComparisonCenter_im : normComparisonCenter.im = 3 / 2 := by simp [normComparisonCenter, UpperHalfPlane.im]

private lemma real_det_eq_one (γ : SL(2, ℤ)) :
    (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

private lemma weighted_bottom_row_sq_pos (γ : SL(2, ℤ)) : 0 < 4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2 := by
  have hDetAux4 := real_det_eq_one γ
  by_contra h
  have hc : (γ 1 0 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  have hd : (γ 1 1 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  rw [hc, hd] at hDetAux4
  simp at hDetAux4

private lemma coe_smul_normComparisonCenter (γ : SL(2, ℤ)) :
    ((γ • normComparisonCenter : ℍ) : ℂ) =
      ((γ 0 0 : ℝ) * (3 / 2 * I) + (γ 0 1 : ℝ)) / ((γ 1 0 : ℝ) * (3 / 2 * I) + (γ 1 1 : ℝ)) := by
  rw [coe_specialLinearGroup_apply]
  simp [normComparisonCenter]

private lemma re_smul_normComparisonCenter (γ : SL(2, ℤ)) :
    (γ • normComparisonCenter).re =
      (9 * (γ 0 0 : ℝ) * γ 1 0 + 4 * γ 0 1 * γ 1 1)
          / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := weighted_bottom_row_sq_pos γ
  rw [UpperHalfPlane.re, coe_smul_normComparisonCenter, Complex.div_re]
  simp [Complex.normSq_apply]
  field_simp
  ring

private lemma im_smul_normComparisonCenter (γ : SL(2, ℤ)) :
    (γ • normComparisonCenter).im = 6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := weighted_bottom_row_sq_pos γ
  have hDetAux4 := real_det_eq_one γ
  rw [UpperHalfPlane.im, coe_smul_normComparisonCenter, Complex.div_im]
  simp [Complex.normSq_apply]
  field_simp
  linear_combination (6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2)) * hDetAux4

theorem cosh_dist_center_smul (γ : SL(2, ℤ)) :
    Real.cosh (dist normComparisonCenter (γ • normComparisonCenter)) =
      ((γ 0 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2
          + 4 * (γ 0 1 : ℝ) ^ 2 / 9 + 9 * (γ 1 0 : ℝ) ^ 2 / 4) / 2 := by
  have hN := weighted_bottom_row_sq_pos γ
  have hDetAux4 := real_det_eq_one γ
  rw [cosh_dist', re_smul_normComparisonCenter, im_smul_normComparisonCenter, normComparisonCenter_re, normComparisonCenter_im]
  field_simp
  linear_combination (-5184 * ((γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 + 1)) * hDetAux4

private lemma scaled_cosh_dist_eq_int_sum (γ : SL(2, ℤ)) :
    72 * Real.cosh (dist normComparisonCenter (γ • normComparisonCenter)) =
      ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) := by
  rw [cosh_dist_center_smul]
  push_cast
  ring

private lemma int_eq_zero_of_sq_lt_one {n : ℤ} (h : n ^ 2 < 1) : n = 0 :=
  Int.abs_lt_one_iff.mp ((sq_lt_one_iff_abs_lt_one n).mp h)

private lemma eq_one_or_neg_one_of_sum_lt (γ : SL(2, ℤ))
    (h : 36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 < 88)
        : γ = 1 ∨ γ = -1 := by
  have hDetAux4 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h' := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h'
  have hc : γ 1 0 = 0 := by
    by_contra hc
    have h1 : 1 ≤ γ 1 0 ^ 2 := by
      have := sq_pos_of_ne_zero hc
      omega
    have ha : γ 0 0 = 0 := int_eq_zero_of_sq_lt_one
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 1)])
    have hb : γ 0 1 = 0 := int_eq_zero_of_sq_lt_one
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 0)])
    rw [ha, hb] at hDetAux4
    simp at hDetAux4
  rw [hc, mul_zero, sub_zero] at hDetAux4
  have hb : γ 0 1 = 0 := by
    apply int_eq_zero_of_sq_lt_one
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hDetAux4 with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    · rw [ha, hd, hc] at h
      nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hDetAux4 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

theorem smul_center_eq_self_iff (γ : SL(2, ℤ)) :
    γ • normComparisonCenter = normComparisonCenter ↔ γ = 1 ∨ γ = -1 := by
  constructor
  · intro h
    apply eq_one_or_neg_one_of_sum_lt
    have hPowerLower := scaled_cosh_dist_eq_int_sum γ
    rw [h, dist_self, Real.cosh_zero] at hPowerLower
    have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
      rw [← hPowerLower]; norm_num
    exact_mod_cast this
  · rintro (rfl | rfl) <;> simp

private lemma cosh_two_fifths_lt_nine_eighths : Real.cosh (2 / 5) < 9 / 8 := by
  calc Real.cosh (2 / 5) ≤ Real.exp ((2 / 5) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ < 1 / (1 - (2 / 5) ^ 2 / 2) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    _ < 9 / 8 := by norm_num

theorem two_fifths_le_dist_center_smul {γ : SL(2, ℤ)} (hγ : γ • normComparisonCenter ≠ normComparisonCenter) :
    2 / 5 ≤ dist normComparisonCenter (γ • normComparisonCenter) := by
  by_contra hlt
  push Not at hlt
  apply hγ
  rw [smul_center_eq_self_iff]
  apply eq_one_or_neg_one_of_sum_lt
  have hCosh : Real.cosh (dist normComparisonCenter (γ • normComparisonCenter)) < Real.cosh (2 / 5) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    exact hlt
  have hPowerLower := scaled_cosh_dist_eq_int_sum γ
  have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
    rw [← hPowerLower]; linarith [cosh_two_fifths_lt_nine_eighths]
  exact_mod_cast this

theorem dist_center_smul_le_log_bound {γ : SL(2, ℤ)} {T : ℝ} (hT : 1 ≤ T)
    (hγ : ∀ i j, |(γ i j : ℝ)| ≤ T) :
        dist normComparisonCenter (γ • normComparisonCenter) ≤ 2 * Real.log T + 2 := by
  have hsq : ∀ i j, (γ i j : ℝ) ^ 2 ≤ T ^ 2 := fun i j => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hγ i j) 2
  set d := dist normComparisonCenter (γ • normComparisonCenter)
  have hCosh : Real.cosh d ≤ 169 * T ^ 2 / 72 := by
    rw [cosh_dist_center_smul]
    linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
  have hExp : Real.exp d ≤ 2 * Real.cosh d := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-d)]
  have he : 25 / 4 ≤ Real.exp 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (zero_le_one' ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith
  have hT0 : 0 < T := by linarith
  have hrhs : Real.exp (2 * Real.log T + 2) = T ^ 2 * Real.exp 2 := by
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hT0]
    ring
  rw [← Real.exp_le_exp, hrhs]
  nlinarith [sq_nonneg T]

end UpperHalfPlane
