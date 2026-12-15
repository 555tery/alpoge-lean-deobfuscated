/- Reading edition
Proves smoothness of convolution with a compactly supported smooth kernel, expresses both
Wirtinger derivatives through translated test functions, and bounds the support radius.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

namespace ArithmeticCore.Hyperbolic2.WirtingerConvolution

variable {n : ℕ} {ρ : ComplexVec n → ℝ} {f : ComplexVec n → ℂ}

theorem isTestFunctionOn_kernel_sub (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (y : ComplexVec n) :
    isTestFunctionOn univ (fun x => ((ρ (y - x) : ℝ) : ℂ)) := by
  refine ⟨ofRealCLM.contDiff.comp (hρ.comp (contDiff_const.sub contDiff_id)), ?_, subset_univ _⟩
  have h1 : HasCompactSupport (fun x => ρ (y - x)) := hc.comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

theorem convolution_eq_integral_mul_kernel (y : ComplexVec n) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = ∫ x, f x * ((ρ (y - x) : ℝ) : ℂ) := by
  rw [convolution_lsmul_swap]
  congr 1
  ext x
  rw [Complex.real_smul, mul_comm]

private theorem fderiv_kernel_sub (hρ : ContDiff ℝ ∞ ρ) (y x w : ComplexVec n) :
    fderiv ℝ (fun x => ((ρ (y - x) : ℝ) : ℂ)) x w = -((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have hd : HasFDerivAt ρ (fderiv ℝ ρ (y - x)) (y - x) :=
    ((hρ.differentiable (by simp)) (y - x)).hasFDerivAt
  have hs : HasFDerivAt (fun x : ComplexVec n => y - x) (-ContinuousLinearMap.id ℝ (ComplexVec n)) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).const_sub y
  have h : HasFDerivAt (fun x => ((ρ (y - x) : ℝ) : ℂ)) _ x :=
    (ofRealCLM.hasFDerivAt (x := ρ (y - x))).comp x (hd.comp x hs)
  rw [h.fderiv]
  simp

private theorem integrable_mul_continuous_compact (hf : LocallyIntegrable f volume) {g : ComplexVec n → ℂ}
    (hg : Continuous g) (hcg : HasCompactSupport g) : Integrable (fun x => f x * g x) := by
  simpa [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hg hcg

theorem integrable_mul_dz_test (hf : LocallyIntegrable f volume) {θ : ComplexVec n → ℂ} (hθ : isTestFunctionOn univ θ)
    (v : ComplexVec n) : Integrable (fun x => f x * exists_conjugating θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine integrable_mul_continuous_compact hf ?_ ?_
  · unfold exists_conjugating
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : ComplexVec n →L[ℝ] ℂ => (T v - I * T (I • v)) / 2) (by simp)

theorem integrable_mul_test_function_deriv (hf : LocallyIntegrable f volume) {θ : ComplexVec n → ℂ} (hθ : isTestFunctionOn univ θ)
    (v : ComplexVec n) : Integrable (fun x => f x * wirtingerDbar θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine integrable_mul_continuous_compact hf ?_ ?_
  · unfold wirtingerDbar
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : ComplexVec n →L[ℝ] ℂ => (T v + I * T (I • v)) / 2) (by simp)

theorem integrable_mul_test_function (hf : LocallyIntegrable f volume) {θ : ComplexVec n → ℂ} (hθ : isTestFunctionOn univ θ) :
    Integrable (fun x => f x * θ x) :=
  integrable_mul_continuous_compact hf hθ.1.continuous hθ.2.1

theorem contDiff_convolution2 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (ρ ⋆[lsmul ℝ ℝ, volume] f) :=
  hc.contDiff_convolution_left (lsmul ℝ ℝ) hρ hf

private theorem fderiv_convolution_eq_integral (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : ComplexVec n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) y w = ∫ x, f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have hContDiff : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hI : ConvolutionExistsAt (fderiv ℝ ρ) f y ((lsmul ℝ ℝ).precompL (ComplexVec n)) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp)) hf y
  rw [(hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hContDiff hf y).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply (show Integrable (fun t =>
      (lsmul ℝ ℝ).precompL (ComplexVec n) (fderiv ℝ ρ t) (f (y - t))) volume from hI)]
  simp only [precompL_apply, lsmul_apply]
  rw [← integral_sub_left_eq_self _ volume y]
  congr 1
  ext x
  rw [sub_sub_cancel, Complex.real_smul, mul_comm]

private theorem integrable_mul_fderiv_kernel (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : ComplexVec n) :
    Integrable (fun x => f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ)) := by
  have hd : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  refine integrable_mul_continuous_compact hf (by fun_prop) ?_
  have h1 : HasCompactSupport (fun x => fderiv ℝ ρ (y - x)) :=
    (hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun T : ComplexVec n →L[ℝ] ℝ => ((T w : ℝ) : ℂ)) (by simp)

theorem wirtingerDz_convolution (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : ComplexVec n) :
    exists_conjugating (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * exists_conjugating (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrable_mul_fderiv_kernel hρ hc hf y v
  have hb := (integrable_mul_fderiv_kernel hρ hc hf y (I • v)).const_mul I
  unfold exists_conjugating
  simp only [fderiv_kernel_sub hρ, fderiv_convolution_eq_integral hρ hc hf]
  rw [← integral_const_mul, ← integral_sub ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem wirtingerDbar_convolution (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : ComplexVec n) :
    wirtingerDbar (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * wirtingerDbar (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrable_mul_fderiv_kernel hρ hc hf y v
  have hb := (integrable_mul_fderiv_kernel hρ hc hf y (I • v)).const_mul I
  unfold wirtingerDbar
  simp only [fderiv_kernel_sub hρ, fderiv_convolution_eq_integral hρ hc hf]
  rw [← integral_const_mul, ← integral_add ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem convolution_eq_zero_of_norm_gt {r R : ℝ} (hρ : ∀ t : ComplexVec n, r ≤ ‖t‖ → ρ t = 0)
    (hf : ∀ x : ComplexVec n, R < ‖x‖ → f x = 0) (y : ComplexVec n) (hy : R + r < ‖y‖) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = 0 := by
  rw [convolution_lsmul]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : r ≤ ‖t‖
  · simp [hρ t ht]
  · have h1 : R < ‖y - t‖ := by
      have := norm_sub_norm_le y t
      linarith [not_le.mp ht]
    simp [hf _ h1]

end ArithmeticCore.Hyperbolic2.WirtingerConvolution
