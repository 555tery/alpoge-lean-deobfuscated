/- Reading edition
Proves analyticity inside a polydisc from a Cauchy integral representation by treating the
kernel as an analytic family of continuous functions on an angle box.
-/

import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.holomorphicMeanValueAndMontel.AnalyticityFromTorusRepresentation

variable {n : ℕ}

private lemma clamped_angles_mem_icc (θ : Fin n → ℝ) :
    (fun i => max 0 (min (θ i) (2 * Real.pi))) ∈ Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi) :=
  ⟨fun i => le_max_left _ _, fun i => max_le (by positivity) (min_le_right _ _)⟩

private def clampAngles (θ : Fin n → ℝ) : Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi) :=
  ⟨_, clamped_angles_mem_icc θ⟩

private lemma continuous_clamp_angles : Continuous (clampAngles (n := n)) :=
  Continuous.subtype_mk (continuous_pi fun i =>
    continuous_const.max ((continuous_apply i).min continuous_const)) _

private lemma clamp_angles_eq_self {θ : Fin n → ℝ} (hθ : θ ∈ Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)) :
    (clampAngles θ : Fin n → ℝ) = θ := by
  funext i
  simp [clampAngles, min_eq_left (hθ.2 i)]
  exact hθ.1 i

private lemma ring_inverse_apply_of_isUnit {X : Type*} [TopologicalSpace X] {u : C(X, ℂ)} (hu : IsUnit u) (x : X) :
    Ring.inverse u x = (u x)⁻¹ := by
  have h := congrArg (fun v : C(X, ℂ) => v x) (Ring.inverse_mul_cancel u hu)
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply] at h
  exact eq_inv_of_mul_eq_one_left h

private def weightedAngleIntegral (G : (Fin n → ℝ) → ℂ) (hG : Continuous G) :
    C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), G θ * φ (clampAngles θ)
      map_add' := fun φ ψ => by
        have hi : ∀ χ : C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ),
            IntegrableOn (fun θ => G θ * χ (clampAngles θ)) (Icc 0 fun _ => 2 * Real.pi) := fun χ =>
          (hG.mul (χ.continuous.comp continuous_clamp_angles)).continuousOn.integrableOn_compact
            isCompact_Icc
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (hi φ) (hi ψ)
      map_smul' := fun c φ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
        exact integral_const_mul c _ }
    (∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ‖G θ‖) (fun φ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun θ => ?_)
      · exact ((hG.norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (norm_nonneg _))

private def expPhase (y : Fin n → ℂ) (R : ℝ) (j : Fin n) :
    C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ) :=
  ⟨fun θ => y j + R * exp ((θ : Fin n → ℝ) j * I), continuous_const.add (continuous_const.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_subtype_val)).mul continuous_const)))⟩

private lemma isUnit_torus_coordinate_sub {y : Fin n → ℂ} {R : ℝ} {j : Fin n} {w : ℂ} (hw : ‖w - y j‖ < R) :
    IsUnit (expPhase y R j - w • 1) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro θ h
  simp only [expPhase, ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one] at h
  have h' : w - y j = R * exp ((θ : Fin n → ℝ) j * I) := by linear_combination -h
  have hR : 0 ≤ R := (norm_nonneg _).trans hw.le
  rw [h', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hR] at hw
  exact lt_irrefl _ hw

private def torusCauchyKernel (y : Fin n → ℂ) (R : ℝ) (z : Fin n → ℂ) :
    C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ) :=
  ∏ j, Ring.inverse (expPhase y R j - z j • 1)

private lemma torus_cauchy_kernel_apply {y : Fin n → ℂ} {R : ℝ} {z : Fin n → ℂ} (hz : z ∈ ball y R)
    (θ : Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)) :
    torusCauchyKernel y R z θ = ∏ j, (y j + R * exp ((θ : Fin n → ℝ) j * I) - z j)⁻¹ := by
  rw [torusCauchyKernel, ContinuousMap.prod_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hw : ‖z j - y j‖ < R := by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist z y j).trans_lt (mem_ball.1 hz)
  rw [ring_inverse_apply_of_isUnit (isUnit_torus_coordinate_sub hw)]
  simp [expPhase]

private lemma analyticAt_torus_cauchy_kernel {y : Fin n → ℂ} {R : ℝ} {z : Fin n → ℂ} (hz : z ∈ ball y R) :
    AnalyticAt ℂ (torusCauchyKernel y R) z := by
  have : torusCauchyKernel y R = fun x => ∏ j ∈ Finset.univ, Ring.inverse (expPhase y R j - x j • 1) := by
    funext x
    simp [torusCauchyKernel]
  rw [this]
  refine Finset.analyticAt_fun_prod (𝕜 := ℂ) (A := C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ))
    (Finset.univ : Finset (Fin n)) fun j _ => ?_
  have hw : ‖z j - y j‖ < R := by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist z y j).trans_lt (mem_ball.1 hz)
  have hu := isUnit_torus_coordinate_sub hw
  have hinv : AnalyticAt ℂ Ring.inverse (expPhase y R j - z j • 1) := by
    have := analyticAt_inverse (𝕜 := ℂ) hu.unit
    rwa [hu.unit_spec] at this
  have hBounds2 : AnalyticAt ℂ (fun x : Fin n → ℂ => expPhase y R j - x j • 1) z :=
    analyticAt_const.sub
      (((ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z).smul analyticAt_const)
  exact AnalyticAt.comp (g := Ring.inverse) (f := fun x : Fin n → ℂ => expPhase y R j - x j • 1)
    hinv hBounds2

private lemma torus_map_mem_closed_ball2 {y : Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R) (θ : Fin n → ℝ) :
    torusMap y (fun _ => R) θ ∈ closedBall y R := by
  rw [mem_closedBall, dist_pi_le_iff hR]
  intro j
  simp [torusMap, dist_eq_norm, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hR]

theorem analyticOnNhd_of_torus_representation {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} {R : ℝ}
    (hR : 0 < R) (hc : ContinuousOn f (closedBall y R))
    (hrep : ∀ z ∈ ball y R, f z = ((2 * Real.pi * I : ℂ) ^ n)⁻¹ *
      torusIntegral (fun ζ => (∏ j, (ζ j - z j)⁻¹) * f ζ) y (fun _ => R)) :
    AnalyticOnNhd ℂ f (ball y R) := by
  intro z₀ hz₀
  set G : (Fin n → ℝ) → ℂ := fun θ => ((2 * Real.pi * I : ℂ) ^ n)⁻¹ *
    ((∏ i, (R : ℂ) * exp (θ i * I) * I) * f (torusMap y (fun _ => R) θ)) with hGEq2
  have hG : Continuous G := by
    have hf : Continuous fun θ => f (torusMap y (fun _ => R) θ) :=
      hc.comp_continuous (by unfold torusMap; fun_prop) (torus_map_mem_closed_ball2 hR.le)
    have hp : Continuous fun θ : Fin n → ℝ => ∏ i, (R : ℂ) * exp (θ i * I) * I :=
      continuous_finsetProd _ fun i _ => by fun_prop
    exact continuous_const.mul (hp.mul hf)
  have hAnalyticAt4 : AnalyticAt ℂ (fun z => weightedAngleIntegral G hG (torusCauchyKernel y R z)) z₀ :=
    (weightedAngleIntegral G hG).analyticAt _ |>.comp (analyticAt_torus_cauchy_kernel hz₀)
  refine hAnalyticAt4.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
  rw [hrep z hz, torusIntegral, ← integral_const_mul]
  simp only [weightedAngleIntegral, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
  rw [torus_cauchy_kernel_apply hz, clamp_angles_eq_self hθ, hGEq2]
  simp only [smul_eq_mul, torusMap]
  ring

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.holomorphicMeanValueAndMontel.AnalyticityFromTorusRepresentation
