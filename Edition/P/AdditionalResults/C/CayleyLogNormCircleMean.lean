/- Reading edition
Proves circle integrability and a mean inequality for the logarithmic norm of a
holomorphic function pulled back through the centered Cayley map.
-/

module
public import P.AdditionalResults.C.CenteredCayleyHyperbolicBalls
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private theorem analyticOnNhd_centeredCayley_comp {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) : AnalyticOnNhd ℂ (fun w ↦ F (ofComplex (centeredCayley z w))) (Metric.ball 0 1) := by
  have h₁ : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hF
  have h₂ : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ centeredCayley z) (Metric.ball 0 1) :=
    h₁.comp (analyticOnNhd_centeredCayley z).differentiableOn
      fun w hw ↦ centeredCayley_im_pos z (mem_ball_zero_iff.mp hw)
  exact h₂.analyticOnNhd Metric.isOpen_ball

private theorem closedBall_abs_subset_unit_ball {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball 0 1 :=
  Metric.closedBall_subset_ball (by rwa [abs_of_nonneg hr₀])

theorem circleIntegrable_log_norm_cayley {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    CircleIntegrable (fun w ↦ Real.log ‖F (ofComplex (centeredCayley z w))‖) 0 r := by
  exact (((analyticOnNhd_centeredCayley_comp hF z).mono (closedBall_abs_subset_unit_ball hr₀ hr₁)).mono
    Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm

theorem log_norm_le_circleAverage_cayley {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    {z : ℍ} (hz : F z ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.log ‖F z‖ ≤
      Real.circleAverage (fun w ↦ Real.log ‖F (ofComplex (centeredCayley z w))‖) 0 r := by
  have hVal2 : F (ofComplex (centeredCayley z 0)) = F z := by rw [centeredCayley_zero, ofComplex_apply]
  rcases hr₀.eq_or_lt with rfl | hr
  · refine (Real.circleAverage_const_on_circle fun x hx ↦ ?_).ge
    simp only [abs_zero, Metric.sphere_zero, Set.mem_singleton_iff] at hx
    rw [hx, hVal2]
  have hA := (analyticOnNhd_centeredCayley_comp hF z).mono (closedBall_abs_subset_unit_ball hr₀ hr₁)
  have hg0 : (fun w ↦ F (ofComplex (centeredCayley z w))) 0 ≠ 0 := by simpa only [hVal2] using hz
  rw [hA.circleAverage_log_norm hr.ne' hg0]
  simp only [hVal2]
  refine le_add_of_nonneg_left (finsum_nonneg fun u ↦ ?_)
  by_cases hd : MeromorphicOn.divisor (fun w ↦ F (ofComplex (centeredCayley z w)))
      (Metric.closedBall 0 |r|) u = 0
  · simp [hd]
  have hu : u ∈ Metric.closedBall (0 : ℂ) |r| :=
    (MeromorphicOn.divisor _ _).supportWithinDomain hd
  refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA u) ?_
  by_cases hAux4 : u = 0
  · simp [hAux4]
  rw [mem_closedBall_zero_iff, abs_of_nonneg hr₀] at hu
  apply Real.log_nonneg
  rw [zero_sub, norm_neg, le_mul_inv_iff₀ (norm_pos_iff.mpr hAux4), one_mul]
  exact hu

end UpperHalfPlane
