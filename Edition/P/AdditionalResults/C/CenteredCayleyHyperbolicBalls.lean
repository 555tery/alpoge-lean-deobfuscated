/- Reading edition
Proves analyticity and injectivity of the centered Cayley map, computes hyperbolic
distance from its center, and identifies the images of concentric disks.
-/

module
public import P.AdditionalResults.U.UpperHalfPlaneNormComparisonData
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open scoped ComplexConjugate

private theorem centeredCayley_def (z : ℍ) (w : ℂ) :
    centeredCayley z w = (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w)) :=
  rfl

private theorem coe_eq_re_add_im_mul_I (z : ℍ) : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem conj_coe_eq_re_sub_im_mul_I (z : ℍ) : conj (z : ℂ) = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  simp [← h] at hw

private theorem centeredCayley_sub_center (z : ℍ) {w : ℂ} (hw : 1 - w ≠ 0) :
    centeredCayley z w - z = (z.im : ℂ) * Complex.I * (2 * w) / (1 - w) := by
  rw [centeredCayley_def, coe_eq_re_add_im_mul_I]
  field_simp
  ring

private theorem centeredCayley_sub_conj_center (z : ℍ) {w : ℂ} (hw : 1 - w ≠ 0) :
    centeredCayley z w - conj (z : ℂ) = (z.im : ℂ) * Complex.I * 2 / (1 - w) := by
  rw [centeredCayley_def, conj_coe_eq_re_sub_im_mul_I]
  field_simp
  ring

theorem centeredCayley_zero (z : ℍ) : centeredCayley z 0 = z := by
  rw [centeredCayley_def, coe_eq_re_add_im_mul_I]
  simp

theorem centeredCayley_im (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    (centeredCayley z w).im = z.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h1 : Complex.normSq (1 - w) ≠ 0 :=
    (Complex.normSq_pos.mpr (one_sub_ne_zero_of_norm_lt_one hw)).ne'
  rw [centeredCayley_def, mul_div_assoc, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.div_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, Complex.normSq_apply] at h1 ⊢
  field_simp
  ring

theorem centeredCayley_im_pos (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) : 0 < (centeredCayley z w).im := by
  rw [centeredCayley_im z hw]
  have h1 : 0 < ‖1 - w‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one hw)
  have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have := z.im_pos
  positivity

theorem analyticOnNhd_centeredCayley (z : ℍ) : AnalyticOnNhd ℂ (centeredCayley z) (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro w hw
  have h1 : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one (by simpa using hw)
  rw [show centeredCayley z = fun w ↦ (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w)) from
    funext (centeredCayley_def z)]
  fun_prop (disch := exact h1)

theorem injOn_centeredCayley (z : ℍ) : Set.InjOn (centeredCayley z) (Metric.ball 0 1) := by
  intro w₁ hw₁ w₂ hw₂ h
  have h₁ : 1 - w₁ ≠ 0 := one_sub_ne_zero_of_norm_lt_one (by simpa using hw₁)
  have h₂ : 1 - w₂ ≠ 0 := one_sub_ne_zero_of_norm_lt_one (by simpa using hw₂)
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  simp only [centeredCayley_def, add_right_inj] at h
  field_simp at h
  linear_combination h / 2

theorem dist_centeredCayley_eq_artanh (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    dist z (ofComplex (centeredCayley z w)) = 2 * Real.artanh ‖w‖ := by
  have h1 := one_sub_ne_zero_of_norm_lt_one hw
  have hFirst : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1
  have hy := z.im_pos
  have hζ : ((ofComplex (centeredCayley z w) : ℍ) : ℂ) = centeredCayley z w := by
    rw [ofComplex_apply_of_im_pos (centeredCayley_im_pos z hw)]
  have e1 : ‖(z : ℂ) - centeredCayley z w‖ = 2 * z.im * ‖w‖ / ‖1 - w‖ := by
    rw [norm_sub_rev, centeredCayley_sub_center z h1]
    simp [abs_of_pos hy]
    ring
  have e2 : ‖(z : ℂ) - conj (centeredCayley z w)‖ = 2 * z.im / ‖1 - w‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev, centeredCayley_sub_conj_center z h1]
    simp [abs_of_pos hy]
    ring
  have ht := tanh_half_dist z (ofComplex (centeredCayley z w))
  rw [hζ, Complex.dist_eq, Complex.dist_eq, e1, e2] at ht
  have ht' : Real.tanh (dist z (ofComplex (centeredCayley z w)) / 2) = ‖w‖ := by
    rw [ht]
    field_simp
  rw [← ht', Real.artanh_tanh]
  ring

theorem centeredCayley_image_ball (z : ℍ) (ρ : ℝ) :
    centeredCayley z '' Metric.ball 0 (Real.tanh (ρ / 2)) = (↑) '' Metric.ball z ρ := by
  ext ζ
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    have hw1 : ‖w‖ < 1 := hw.trans (Real.tanh_lt_one _)
    refine ⟨ofComplex (centeredCayley z w), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm, dist_centeredCayley_eq_artanh z hw1]
      have := Real.artanh_lt_artanh (by linarith [norm_nonneg w]) (Real.tanh_lt_one _) hw
      rw [Real.artanh_tanh] at this
      linarith
    · rw [ofComplex_apply_of_im_pos (centeredCayley_im_pos z hw1)]
  · rintro ⟨ζ, hζ, rfl⟩
    rw [Metric.mem_ball] at hζ
    have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
    have hq : (ζ : ℂ) - conj (z : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [ζ.im_pos, z.im_pos]
    have hn : ‖((ζ : ℂ) - z) / ((ζ : ℂ) - conj (z : ℂ))‖ = Real.tanh (dist z ζ / 2) := by
      rw [tanh_half_dist, Complex.dist_eq, Complex.dist_eq, norm_div, norm_sub_rev (ζ : ℂ),
        ← Complex.norm_conj ((z : ℂ) - conj (ζ : ℂ)), map_sub, Complex.conj_conj,
        norm_sub_rev (conj (z : ℂ))]
    refine ⟨((ζ : ℂ) - z) / ((ζ : ℂ) - conj (z : ℂ)), ?_, ?_⟩
    · rw [mem_ball_zero_iff, hn]
      have hd : dist z ζ / 2 < ρ / 2 := by rw [dist_comm]; linarith
      have := Real.neg_one_lt_tanh (dist z ζ / 2)
      have := Real.tanh_lt_one (dist z ζ / 2)
      rwa [← Real.artanh_lt_artanh_iff ⟨by assumption, by assumption⟩
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh, Real.artanh_tanh]
    · rw [centeredCayley_def]
      rw [conj_coe_eq_re_sub_im_mul_I] at hq ⊢
      rw [coe_eq_re_add_im_mul_I z]
      generalize (ζ : ℂ) = a at hq ⊢
      generalize (z.re : ℂ) = x at hq ⊢
      generalize (z.im : ℂ) = y at hy hq ⊢
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      rw [one_add_div hq, one_sub_div hq]
      have hd : a - (x - y * Complex.I) - (a - (x + y * Complex.I)) = 2 * y * Complex.I := by ring
      rw [hd]
      field_simp
      ring

end UpperHalfPlane
