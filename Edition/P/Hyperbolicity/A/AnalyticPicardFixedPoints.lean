/- Reading edition
Proves analytic dependence of polynomial integral equation fixed points on initial values
and coefficients using contraction estimates and invertibility of the linearized equation.
-/

import P.Hyperbolicity.P.PolynomialPicardOperator

noncomputable section

open Filter Topology Metric
open scoped ContDiff NNReal

namespace ArithmeticCore.Hyperbolic2.Log2.AnalyticPicardFixedPoints

variable {N R : ℕ}

private theorem isInvertible_one_sub_of_norm_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : ‖A‖ < 1) : (1 - A).IsInvertible := by
  obtain ⟨u, hu⟩ := IsUnit.one_sub_of_norm_lt_one hA
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) ?_ ?_
  · rw [← hu]; exact u.mul_inv
  · rw [← hu]; exact u.inv_mul

theorem analyticAt_picard_fixed_point (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ)
    (X : ComplexVec N × ComplexVec R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : ComplexVec N) (c : ComplexVec R), ‖y‖ < T → ‖c‖ < ρ →
      PolynomialPicardOperator.picardOperator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → PolynomialPicardOperator.picardOperator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (PolynomialPicardOperator.picardOperator F (y, c)) (Metric.ball 0 (T + 1)))
    (y : ComplexVec N) (c : ComplexVec R) (hy : ‖y‖ < T) (hc : ‖c‖ < ρ) : AnalyticAt ℂ X (y, c) := by
  obtain ⟨hfix, hlt, -, hlip⟩ := hX y c hy hc
  set x₀ := X (y, c)
  let f : (ComplexVec N × ComplexVec R) × (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)) → Fin N → C(Set.Icc (0 : ℝ) 1, ℂ) :=
    fun q => q.2 - PolynomialPicardOperator.picardOperator F q.1 q.2
  have hf : ContDiffAt ℂ ω f ((y, c), x₀) :=
    (analyticAt_snd.sub (PolynomialPicardOperator.analyticAt_picard_operator F ((y, c), x₀))).contDiffAt
  have hP : DifferentiableAt ℂ (PolynomialPicardOperator.picardOperator F (y, c)) x₀ :=
    ((PolynomialPicardOperator.analyticAt_picard_operator F ((y, c), x₀)).comp
      (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun x => ((y, c), x)) x₀)).differentiableAt
  have h₁ : HasFDerivAt (fun x => f ((y, c), x))
      (fderiv ℂ f ((y, c), x₀) ∘L ContinuousLinearMap.inr ℂ (ComplexVec N × ComplexVec R) _) x₀ :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (y, c) x₀)
  have h₂ : HasFDerivAt (fun x => f ((y, c), x)) (1 - fderiv ℂ (PolynomialPicardOperator.picardOperator F (y, c)) x₀) x₀ :=
    (hasFDerivAt_id x₀).sub hP.hasFDerivAt
  have hnorm : ‖fderiv ℂ (PolynomialPicardOperator.picardOperator F (y, c)) x₀‖ < 1 := by
    have := norm_fderiv_le_of_lipschitzOn ℂ (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) hlip
    refine this.trans_lt ?_
    norm_num
  have hinv : (fderiv ℂ f ((y, c), x₀) ∘L ContinuousLinearMap.inr ℂ (ComplexVec N × ComplexVec R) _).IsInvertible := by
    rw [h₁.unique h₂]; exact isInvertible_one_sub_of_norm_lt_one _ hnorm
  have dominanceTransferBound : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hψ := hf.contDiffAt_implicitFunction dominanceTransferBound hinv
  have hGrowthLe3 := hf.implicitFunction_apply_self dominanceTransferBound hinv
  have hRealization := hf.eventually_apply_implicitFunction dominanceTransferBound hinv
  have hfNeZero2 : f ((y, c), x₀) = 0 := sub_eq_zero.2 hfix.symm
  simp only [hfNeZero2] at hRealization
  have hball : ∀ᶠ p in 𝓝 (y, c), hf.implicitFunction dominanceTransferBound hinv p ∈ ball (0 : Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)) (T + 1) :=
    hψ.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by rw [hGrowthLe3]; exact mem_ball_zero_iff.2 hlt))
  have hy' : ∀ᶠ p in 𝓝 (y, c), ‖p.1‖ < T ∧ ‖p.2‖ < ρ :=
    ((continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hy).and
      ((continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hc)
  have heq : hf.implicitFunction dominanceTransferBound hinv =ᶠ[𝓝 (y, c)] X := by
    filter_upwards [hRealization, hball, hy'] with p hp hb ⟨h1, h2⟩
    obtain ⟨-, -, huniq, -⟩ := hX p.1 p.2 h1 h2
    exact huniq _ (mem_ball_zero_iff.1 hb).le (sub_eq_zero.1 hp).symm
  exact hψ.analyticAt.congr heq

end ArithmeticCore.Hyperbolic2.Log2.AnalyticPicardFixedPoints
