/- Reading edition
Replaces a real bound T by the positive quantity |T| + 1 and invokes the supplied
construction to obtain a positive radius and a map.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.P.PolynomialPicardOperator
import P.Hyperbolicity.P.PicardFixedPointForPolynomialFlow
import P.Hyperbolicity.A.AnalyticPicardFixedPoints
import P.Hyperbolicity.E.EndpointFlowFromFixedPoint
import P.Hyperbolicity.P.PolynomialFlowConePreservation

namespace ArithmeticCore.Hyperbolic2.Log2

theorem radius_step_of_positive_scale : PolynomialFlowStep := by
  intro hC N n C T
  set T₁ : ℝ := |T| + 1 with hT₁
  have hTOnePos : 0 < T₁ := by positivity
  obtain ⟨ρ, hρ, X, hX⟩ := Analytic5.exists_unique_fixed_point C.field T₁ hTOnePos
  have han : ∀ (y : ComplexVec N) (c : ComplexVec C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ X (y, c) :=
    fun y c hy hc => AnalyticPicardFixedPoints.analyticAt_picard_fixed_point C.field T₁ ρ X hX y c hy hc
  obtain ⟨hEFix, hESpec⟩ := EndpointFlow.endpoint_flow_properties C.field T₁ ρ hρ X hX han
  set one : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  set E : ComplexVec N × ComplexVec C.R → ComplexVec N := fun p l => X p l one with hE
  have hAnalyticAt : ∀ (y : ComplexVec N) (c : ComplexVec C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ E (y, c) := by
    intro y c hy hc
    rw [analyticAt_pi_iff]
    intro l
    exact ((ContinuousMap.evalCLM ℂ one).comp (ContinuousLinearMap.proj l)).analyticAt _ |>.comp (han y c hy hc)
  refine ⟨ρ / 8, by positivity, E, fun y hy => ?_⟩
  have hy₁ : ‖y‖ < T₁ := by rw [hT₁]; linarith [le_abs_self T]
  have hEY0 : E (y, 0) = y := hEFix y hy₁
  refine ⟨hEY0, fun c => ?_, fun c hc => ?_⟩
  · have h1 := hESpec y c 0 hy₁ (by simpa using half_pos hρ)
    have h2 : HasDerivAt (fun s : ℂ => E (y, s • c)) (fderiv ℂ E (y, 0) (0, (1 : ℂ) • c)) 0 := by
      have hd : HasFDerivAt E (fderiv ℂ E (y, 0)) (y, 0) :=
        ((hAnalyticAt y 0 hy₁ (by simpa using hρ)).differentiableAt).hasFDerivAt
      have hl : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : ComplexVec N), (1 : ℂ) • c) 0 :=
        (hasDerivAt_const (0 : ℂ) y).prodMk ((hasDerivAt_id (0 : ℂ)).smul_const c)
      exact hd.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hl (by simp)
    have h3 := h2.unique h1
    simp only [one_smul, zero_smul] at h3
    rw [h3]
    exact congrArg (fun z => evalFieldCombination C.field z c) (by simpa using hEY0)
  · have hCLe : ‖c‖ ≤ ρ / 8 := by simpa using hc
    have hc' : ‖c‖ < ρ := by linarith
    have hg : ∀ t ∈ Metric.ball (0    : ℂ) 3,
        HasDerivAt (fun t : ℂ => E (y, t • c)) (evalFieldCombination C.field (E (y, t • c)) c) t := by
      intro t ht
      have hTLt : ‖t‖ < 3 := by simpa using ht
      have : ‖t • c‖ < ρ / 2 := by
        rw [norm_smul]
        calc ‖t‖ * ‖c‖ ≤ 3 * (ρ / 8) := by
              apply mul_le_mul hTLt.le hCLe (norm_nonneg _) (by norm_num)
          _ < ρ / 2 := by linarith
      exact hESpec y c t hy₁ this
    have hg0 : E (y, (0 : ℂ) • c) = y := by simpa using hEY0
    have hg1 : E (y, (1 : ℂ) • c) = E (y, c) := by simp
    refine ⟨hAnalyticAt y c hy₁ hc', fun hLeftArg => ?_, fun hRightArg => ?_⟩
    · have := PolynomialFlowConePreservation.flow_one_mem_cone_or_zero hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact hLeftArg)
      rwa [hg1] at this
    · have := PolynomialFlowConePreservation.flow_one_mem_boundary_compl_or_zero hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact hRightArg)
      rwa [hg1] at this

end ArithmeticCore.Hyperbolic2.Log2
