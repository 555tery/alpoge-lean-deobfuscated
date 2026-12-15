/- Reading edition
Bounds the Levi form of a C² function on a compact set by a constant times the squared
norm, and hence bounds integrated Levi forms along holomorphic discs by their Dirichlet
energy.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.HyperbolicBound

private theorem cont_diff_norm_sq5 (k : ℕ) : ContDiff ℝ 2 (normSq2 : ComplexVec k → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem levi_form_norm_sq_eq_norm_sq_deriv (hL : leviFormCalculus) {k : ℕ} {f : ℂ → ComplexVec k} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    leviForm2 (fun t => normSq2 (f t)) z 1 = normSq2 (deriv f z) := by
  have h := hL.2.1 ℂ (ComplexVec k) normSq2 f z 1 (cont_diff_norm_sq5 k).contDiffAt hf
  rw [show (fun t => normSq2 (f t)) = normSq2 ∘ f from rfl, h, fderiv_apply_one_eq_deriv]
  exact (hL.2.2.2 k (f z) (deriv f z)).1

theorem levi_form_le_const_mul_sq_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hf : ∀ y ∈ K, ContDiffAt ℝ 2 f y) :
    ∃ c ≥ 0, ∀ y ∈ K, ∀ v, |leviForm2 f y v| ≤ c * ‖v‖ ^ 2 := by
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ f) y) K := by
    intro y hy
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := (hf y hy).fderiv_right (by norm_num)
    have h0 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ f)) y := h1.fderiv_right (by norm_num)
    exact h0.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun y hy v => ?_⟩
  have hD := hC y hy
  set D := fderiv ℝ (fderiv ℝ f) y
  have h1 : |D v v| ≤ ‖D‖ * ‖v‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact D.le_opNorm₂ v v
  have h2 : |D (I • v) (I • v)| ≤ ‖D‖ * ‖v‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    have := D.le_opNorm₂ (I • v) (I • v)
    rwa [norm_smul, Complex.norm_I, one_mul] at this
  have hDTerm : ‖D‖ ≤ max C 0 := hD.trans (le_max_left _ _)
  have hWitness : 0 ≤ ‖v‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  unfold leviForm2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have := abs_add_le (D v v) (D (I • v) (I • v))
  have h3 : ‖D‖ * ‖v‖ * ‖v‖ ≤ max C 0 * ‖v‖ ^ 2 := by
    rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_right hDTerm hWitness
  have h4 : 0 ≤ max C 0 * ‖v‖ ^ 2 := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem integral_levi_le_const_mul_energy (hL : leviFormCalculus) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : E → ℝ} {K : Set E} (hK : IsCompact K) (hf : ∀ y ∈ K, ContDiffAt ℝ 2 f y) :
    ∃ c ≥ 0, ∀ g : ℂ → E, AnalyticOnNhd ℂ g (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ K) →
      ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => f (g t)) z 1 ≤ c * ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 := by
  obtain ⟨c, hc, hbound⟩ := levi_form_le_const_mul_sq_norm hK hf
  refine ⟨c, hc, fun g hg hKAux6 => ?_⟩
  have hPoint4 : ∀ z ∈ ball (0 : ℂ) 1, leviForm2 (fun t => f (g t)) z 1 ≤ c * ‖deriv g z‖ ^ 2 := by
    intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h := hL.2.1 ℂ E f g z 1 (hf (g z) (hKAux6 z hz')) (hg z hz')
    rw [show (fun t => f (g t)) = f ∘ g from rfl, h, fderiv_apply_one_eq_deriv]
    exact (le_abs_self _).trans (hbound (g z) (hKAux6 z hz') _)
  have hderiv : ContinuousOn (deriv g) (closedBall (0 : ℂ) 1) := hg.deriv.continuousOn
  have hR : IntegrableOn (fun z => c * ‖deriv g z‖ ^ 2) (ball (0 : ℂ) 1) := by
    have : ContinuousOn (fun z => c * ‖deriv g z‖ ^ 2) (closedBall (0 : ℂ) 1) :=
      continuousOn_const.mul (hderiv.norm.pow 2)
    exact (this.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  by_cases hint : IntegrableOn (fun z => leviForm2 (fun t => f (g t)) z 1) (ball (0 : ℂ) 1)
  · calc ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => f (g t)) z 1
        ≤ ∫ z in ball (0 : ℂ) 1, c * ‖deriv g z‖ ^ 2 := setIntegral_mono_on hint hR measurableSet_ball hPoint4
      _ = c * ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 := integral_const_mul c _
  · rw [integral_undef hint]
    exact mul_nonneg hc (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)

end ArithmeticCore.Hyperbolic2.HyperbolicBound
