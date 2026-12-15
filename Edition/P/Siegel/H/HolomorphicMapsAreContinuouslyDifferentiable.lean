/- Reading edition
Shows complex differentiable maps on open sets of finite-dimensional complex space have
continuous directional derivatives, and deduces they are continuously differentiable of
order one.
-/

import Mathlib
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
set_option autoImplicit false

namespace Siegel2

private theorem hasDerivAt_line4 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} (y v : E) (t : ℂ)
    (hf : DifferentiableAt ℂ f (y + t • v)) :
    HasDerivAt (fun s : ℂ => f (y + s • v)) (fderiv ℂ f (y + t • v) v) t := by
  have h1 : HasDerivAt (fun s : ℂ => y + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  exact hf.hasFDerivAt.comp_hasDerivAt t h1

private theorem continuousOn_fderiv_apply_of_holomorphic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {D : Set E} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (v : E) :
    ContinuousOn (fun x => fderiv ℂ f x v) D := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
  have hK : Metric.closedBall x₀ (ρ / 2) ⊆ D :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have huc := (isCompact_closedBall x₀ (ρ / 2)).uniformContinuousOn_of_continuous
    (hf.continuousOn.mono hK)
  set r : ℝ := ρ / 4 / (‖v‖ + 1) with hrDef
  have hr : 0 < r := by positivity
  have hr0 : r ≠ 0 := hr.ne'
  have hrv : r * ‖v‖ ≤ ρ / 4 := by
    calc r * ‖v‖ ≤ r * (‖v‖ + 1) := by nlinarith [norm_nonneg v]
      _ = ρ / 4 := by rw [hrDef]; field_simp
  have hmem : ∀ y, dist y x₀ < ρ / 4 → ∀ t : ℂ, ‖t‖ ≤ r →
      y + t • v ∈ Metric.closedBall x₀ (ρ / 2) := by
    intro y hy t ht
    rw [Metric.mem_closedBall]
    calc dist (y + t • v) x₀ ≤ dist y x₀ + ‖t • v‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ ρ / 4 + ρ / 4 := by
          gcongr
          rw [norm_smul]
          calc ‖t‖ * ‖v‖ ≤ r * ‖v‖ := by gcongr
            _ ≤ ρ / 4 := hrv
      _ = ρ / 2 := by ring
  have hDistSelf : dist x₀ x₀ < ρ / 4 := by rw [dist_self]; positivity
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hUnifCont⟩ := Metric.uniformContinuousOn_iff.mp huc (ε * r / 2) (by positivity)
  refine ⟨min δ (ρ / 4), lt_min hδ (by positivity), fun {x} _ hx => ?_⟩
  have hDistDelta : dist x x₀ < δ := hx.trans_le (min_le_left _ _)
  have hDistRho : dist x x₀ < ρ / 4 := hx.trans_le (min_le_right _ _)
  have hg : ∀ t : ℂ, ‖t‖ ≤ r → HasDerivAt (fun s : ℂ => f (x + s • v) - f (x₀ + s • v))
      (fderiv ℂ f (x + t • v) v - fderiv ℂ f (x₀ + t • v) v) t := fun t ht =>
    (hasDerivAt_line4 x v t (hf.differentiableAt (hD.mem_nhds (hK (hmem x hDistRho t ht))))).sub
      (hasDerivAt_line4 x₀ v t (hf.differentiableAt (hD.mem_nhds (hK (hmem x₀ hDistSelf t ht)))))
  have hdc : DiffContOnCl ℂ (fun s : ℂ => f (x + s • v) - f (x₀ + s • v)) (Metric.ball 0 r) := by
    refine DifferentiableOn.diffContOnCl_ball (fun t ht => ?_) subset_rfl
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    exact (hg t ht).differentiableAt.differentiableWithinAt
  have hbound : ∀ t ∈ Metric.sphere (0 : ℂ) r,
      ‖f (x + t • v) - f (x₀ + t • v)‖ ≤ ε * r / 2 := by
    intro t ht
    rw [mem_sphere_zero_iff_norm] at ht
    have hDistShift : dist (x + t • v) (x₀ + t • v) < δ := by rwa [dist_add_right]
    have := hUnifCont _ (hmem x hDistRho t ht.le) _ (hmem x₀ hDistSelf t ht.le) hDistShift
    rw [dist_eq_norm] at this
    exact this.le
  have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc hbound
  rw [(hg 0 (by simpa using hr.le)).deriv] at hest
  simp only [zero_smul, add_zero] at hest
  rw [dist_eq_norm]
  calc ‖fderiv ℂ f x v - fderiv ℂ f x₀ v‖ ≤ ε * r / 2 / r := hest
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

theorem holomorphic_contDiffOn_one : HolomorphicImpliesContDiffOne := by
  intro n κ _ f D hD hf
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hD]
  refine ⟨hf, fun h => absurd h (by simp), ?_⟩
  rw [contDiffOn_zero, continuousOn_clm_apply]
  exact continuousOn_fderiv_apply_of_holomorphic hD hf

end Siegel2
