/- Reading edition
Shows that the weighted logarithmic Gram potential along an analytic cone frame is twice
continuously differentiable and has Levi form equal to the cone’s triple form.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.AnalyticFrameLeviIdentity

open ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma levi_form_const_mul_sub_const_mul_add {f g h : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (a b : ℝ) (v : ℂ) :
    leviForm2 (fun t => a * f t - b * g t + h t) z v = a * leviForm2 f z v - b * leviForm2 g z v + leviForm2 h z v := by
  have hd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ h t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hh.eventually (by simp)] with t h1 h2 h3
    exact ⟨h1.differentiableAt (by norm_num), h2.differentiableAt (by norm_num),
      h3.differentiableAt (by norm_num)⟩
  have heq : fderiv ℝ (fun t => a * f t - b * g t + h t) =ᶠ[𝓝 z]
      fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t := by
    filter_upwards [hd] with t ⟨h1, h2, h3⟩
    exact (((h1.hasFDerivAt.const_mul a).sub (h2.hasFDerivAt.const_mul b)).add h3.hasFDerivAt).fderiv
  have hF : ∀ {k : ℂ → ℝ}, ContDiffAt ℝ 2 k z → DifferentiableAt ℝ (fderiv ℝ k) z := fun hk =>
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold leviForm2
  have h2 : fderiv ℝ (fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t) z =
      a • fderiv ℝ (fderiv ℝ f) z - b • fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ h) z :=
    ((((hF hf).hasFDerivAt.const_smul a).sub ((hF hg).hasFDerivAt.const_smul b)).add (hF hh).hasFDerivAt).fderiv
  rw [heq.fderiv_eq, h2]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma cont_diff_at_block_min_gram {k : ℕ} {B : ℂ → Fin k → ComplexVec N} {z : ℂ} (hB : ContDiffAt ℝ 2 B z) :
    ContDiffAt ℝ 2 (fun t => blockMinGram (B t)) z := by
  have hc : ∀ a i, ContDiffAt ℝ 2 (fun t => B t a i) z := fun a i =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hB a) i
  have hs : ∀ a i, ContDiffAt ℝ 2 (fun t => star (B t a i)) z := fun a i =>
    (Complex.conjCLE.contDiff.contDiffAt).comp z (hc a i)
  have hm : ∀ a b, ContDiffAt ℝ 2 (fun t => star (B t a) ⬝ᵥ B t b) z := fun a b => by
    simp only [dotProduct, Pi.star_apply]
    exact ContDiffAt.sum fun i _ => (hs a i).mul (hc b i)
  unfold blockMinGram
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  refine (Complex.reCLM.contDiff.contDiffAt).comp z (ContDiffAt.sum fun σ _ => ?_)
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => hm _ _)

private lemma sum_norm_sq_pos7 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma cont_diff_at_log_sum_norm_sq_of_ne_zero {y : ComplexVec N} (hy : y ≠ 0) : ContDiffAt ℝ 2 (fun w => Real.log (normSq2 w)) y := by
  have h : ContDiffAt ℝ 2 (fun w : ComplexVec N => normSq2 w) y := by
    unfold normSq2
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 contDiffAt_id i).norm_sq (𝕜 := ℂ)
  exact h.log (sum_norm_sq_pos7 hy).ne'

theorem cont_diff_at_and_levi_form_of_analytic_frame (hL : leviFormCalculus) (hGram14 : GramExistenceAndDeterminantChange) (C : MetricCone3 N n) (δ : ℝ) {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) (X : ℂ → ComplexVec N) (B : ℂ → Fin (n + 1) → ComplexVec N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hF : ∀ᶠ t in 𝓝 z, C.IsFrame2 (X t) (B t)) :
    ContDiffAt ℝ 2 (fun t => weightedLogGramPotential δ φ (X t) (B t)) z ∧
      leviForm2 (fun t => weightedLogGramPotential δ φ (X t) (B t)) z 1 = C.tripleForm δ φ (X z) (deriv X z) := by
  have hF0 := hF.self_of_nhds
  have hXNe : X z ≠ 0 := hF0.1.1
  have hXR : ContDiffAt ℝ 2 X z := (hX.contDiffAt (n := 2)).restrict_scalars ℝ
  have hBReal : ContDiffAt ℝ 2 B z := (hB.contDiffAt (n := 2)).restrict_scalars ℝ
  have hEstimate2 : 0 < blockMinGram (B z) := ((hGram14 N (n + 1)).1 (B z)).2.1.2 hF0.2.2
  have h1 : ContDiffAt ℝ 2 (fun t => Real.log (blockMinGram (B t))) z := (cont_diff_at_block_min_gram hBReal).log hEstimate2.ne'
  have hlog : ContDiffAt ℝ 2 (fun w => Real.log (normSq2 w)) (X z) := cont_diff_at_log_sum_norm_sq_of_ne_zero hXNe
  have h2 : ContDiffAt ℝ 2 (fun t => Real.log (normSq2 (X t))) z := hlog.comp z hXR
  have hφ2 : ContDiffAt ℝ 2 φ (X z) :=
    (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hXNe)).of_le (by simp)
  have h3 : ContDiffAt ℝ 2 (fun t => φ (X t)) z := hφ2.comp z hXR
  have hWeightDiff : (fun t => weightedLogGramPotential δ φ (X t) (B t)) = fun t =>
      (1 + δ) * Real.log (blockMinGram (B t)) - ((n : ℝ) + 1 - δ) * Real.log (normSq2 (X t)) + φ (X t) := rfl
  refine ⟨?_, ?_⟩
  · rw [hWeightDiff]
    exact ((contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)).add h3
  · rw [hWeightDiff, levi_form_const_mul_sub_const_mul_add h1 h2 h3]
    have e1 := C.isGaussUnit.2.2 X B z hX hB hF
    have e2 : leviForm2 (fun t => Real.log (normSq2 (X t))) z 1 = projectiveMetricSq (X z) (deriv X z) := by
      rw [show (fun t => Real.log (normSq2 (X t))) = (fun w => Real.log (normSq2 w)) ∘ X from rfl,
        hL.2.1 ℂ (ComplexVec N) _ X z 1 hlog hX]
      exact (((hGram14 N 0).2 (X z) hXNe).2 _).1
    have e3 : leviForm2 (fun t => φ (X t)) z 1 = leviForm2 φ (X z) (deriv X z) := by
      rw [show (fun t => φ (X t)) = φ ∘ X from rfl, hL.2.1 ℂ (ComplexVec N) _ X z 1 hφ2 hX]
      rfl
    rw [e1, e2, e3]
    rfl

end ArithmeticCore.Hyperbolic2.AnalyticFrameLeviIdentity
