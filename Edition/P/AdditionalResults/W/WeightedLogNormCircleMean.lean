/- Reading edition
Proves circle integrability of the logarithmic weighted norm in centered disk coordinates
and bounds its central value by a corrected circle average.
-/

module
public import P.AdditionalResults.C.CayleyLogHeightCircleAverage
public import P.AdditionalResults.C.CayleyLogNormCircleMean

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private theorem analyticOnNhd_comp_centeredCayley {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) : AnalyticOnNhd ℂ (fun w ↦ F (ofComplex (centeredCayley z w))) (Metric.ball 0 1) := by
  have h₁ : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hF
  have h₂ : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ centeredCayley z) (Metric.ball 0 1) :=
    h₁.comp (analyticOnNhd_centeredCayley z).differentiableOn
      fun w hw ↦ centeredCayley_im_pos z (mem_ball_zero_iff.mp hw)
  exact h₂.analyticOnNhd Metric.isOpen_ball

private theorem sphere_abs_subset_unit_ball {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball 0 1 := by
  intro w hw
  rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr₀] at hw
  rw [mem_ball_zero_iff, hw]
  exact hr₁

private theorem log_weightedNorm_centeredCayley (F : ℍ → ℂ) (k : ℝ) (z : ℍ) {w : ℂ}
    (hw : ‖w‖ < 1) (hF : F (ofComplex (centeredCayley z w)) ≠ 0) :
    Real.log (weightedNorm k F (ofComplex (centeredCayley z w))) =
      Real.log ‖F (ofComplex (centeredCayley z w))‖ + k * Real.log (centeredCayley z w).im := by
  have hMapAux4 := centeredCayley_im_pos z hw
  have hcoe : (ofComplex (centeredCayley z w)).im = (centeredCayley z w).im := by
    rw [ofComplex_apply_of_im_pos hMapAux4]
    rfl
  rw [weightedNorm, hcoe, Real.log_mul (norm_ne_zero_iff.mpr hF) (Real.rpow_pos_of_pos hMapAux4 k).ne',
    Real.log_rpow hMapAux4]

private theorem circleIntegrable_mul_log_im (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : CircleIntegrable (fun w ↦ k * Real.log (centeredCayley z w).im) 0 r := by
  have hsub := sphere_abs_subset_unit_ball hr₀ hr₁
  refine ContinuousOn.circleIntegrable' (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
  · exact Complex.continuous_im.comp_continuousOn
      ((analyticOnNhd_centeredCayley z).continuousOn.mono hsub)
  · exact fun w hw ↦ (centeredCayley_im_pos z (mem_ball_zero_iff.mp (hsub hw))).ne'

private theorem log_weightedNorm_eq_codiscrete {F : ℍ → ℂ} (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1)
    (hNonzero : ∀ᶠ w in Filter.codiscreteWithin (Metric.ball (0 : ℂ) 1),
      F (ofComplex (centeredCayley z w)) ≠ 0) :
    (fun w ↦ Real.log (weightedNorm k F (ofComplex (centeredCayley z w)))) =ᶠ[
      Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |r|)]
      fun w ↦ Real.log ‖F (ofComplex (centeredCayley z w))‖ + k * Real.log (centeredCayley z w).im := by
  have hsub := sphere_abs_subset_unit_ball hr₀ hr₁
  filter_upwards [Filter.codiscreteWithin_mono hsub hNonzero,
    Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] with w hw hws
  exact log_weightedNorm_centeredCayley F k z (mem_ball_zero_iff.mp (hsub hws)) hw

theorem circleIntegrable_log_weightedNorm {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    CircleIntegrable (fun w ↦ Real.log (weightedNorm k F (ofComplex (centeredCayley z w)))) 0 r := by
  rcases (analyticOnNhd_comp_centeredCayley hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | hNonzero
  · have hsub := sphere_abs_subset_unit_ball hr₀ hr₁
    refine (circleIntegrable_congr fun w hw ↦ ?_).mpr (circleIntegrable_const 0 0 r)
    have h := h0 (hsub hw)
    simp only [Pi.zero_apply] at h
    simp [weightedNorm, h]
  · exact ((circleIntegrable_log_norm_cayley hF z hr₀ hr₁).add
      (circleIntegrable_mul_log_im k z hr₀ hr₁)).congr_codiscreteWithin
      (log_weightedNorm_eq_codiscrete k z hr₀ hr₁ hNonzero).symm

theorem log_weightedNorm_le_circleAverage {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (k : ℝ) {z : ℍ} (hz : F z ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.log (weightedNorm k F z) ≤
      Real.circleAverage (fun w ↦ Real.log (weightedNorm k F (ofComplex (centeredCayley z w)))) 0 r -
        k * Real.log (1 - r ^ 2) := by
  have hVal2 : F (ofComplex (centeredCayley z 0)) = F z := by rw [centeredCayley_zero, ofComplex_apply]
  rcases hr₀.eq_or_lt with rfl | hr
  · simp [centeredCayley_zero, ofComplex_apply]
  have hLogEq2 : Real.log (weightedNorm k F z) = Real.log ‖F z‖ + k * Real.log z.im := by
    rw [weightedNorm, Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.rpow_pos_of_pos z.im_pos k).ne',
      Real.log_rpow z.im_pos]
  rcases (analyticOnNhd_comp_centeredCayley hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | hNonzero
  · have h := h0 (Metric.mem_ball_self one_pos)
    simp only [Pi.zero_apply, hVal2] at h
    exact absurd h hz
  have hAdd2 : Real.circleAverage
      (fun w ↦ Real.log ‖F (ofComplex (centeredCayley z w))‖ + k * Real.log (centeredCayley z w).im) 0 r =
      Real.circleAverage (fun w ↦ Real.log ‖F (ofComplex (centeredCayley z w))‖) 0 r +
        Real.circleAverage (fun w ↦ k * Real.log (centeredCayley z w).im) 0 r :=
    Real.circleAverage_add (circleIntegrable_log_norm_cayley hF z hr₀ hr₁)
      (circleIntegrable_mul_log_im k z hr₀ hr₁)
  have hMapAux4 : Real.circleAverage (fun w ↦ k * Real.log (centeredCayley z w).im) 0 r =
      k * (Real.log z.im + Real.log (1 - r ^ 2)) := by
    rw [← circleAverage_log_im_centeredCayley z hr₀ hr₁]
    exact Real.circleAverage_fun_smul (𝕜 := ℝ) (E := ℝ) (a := k)
  have hIndexJ := log_norm_le_circleAverage_cayley hF hz hr₀ hr₁
  rw [Real.circleAverage_congr_codiscreteWithin (log_weightedNorm_eq_codiscrete k z hr₀ hr₁ hNonzero)
    hr.ne', hAdd2, hMapAux4, hLogEq2]
  linarith [mul_add k (Real.log z.im) (Real.log (1 - r ^ 2))]

end UpperHalfPlane
