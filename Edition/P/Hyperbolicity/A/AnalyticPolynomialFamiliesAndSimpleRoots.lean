/- Reading edition
Establishes joint analyticity of polynomial evaluation in parameters and a scalar
variable, and proves nonvanishing of the scalar derivative at roots satisfying the
auxiliary nonvanishing condition.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Topology

namespace ArithmeticCore.Hyperbolic2.baseData21.BaseComparisonStep.AnalyticPolynomialFamiliesAndSimpleRoots

variable {n : ℕ}

theorem analytic_at_mv_polynomial_eval6 (f : MvPolynomial (Fin n) ℂ) (ξ : ComplexVec n) :
    AnalyticAt ℂ (fun ξ : ComplexVec n => MvPolynomial.eval ξ f) ξ := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun ξ : ComplexVec n => ξ i) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt ξ
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul hi

theorem analyticAt_eval_params_vars (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : ComplexVec n × ℂ) :
    AnalyticAt ℂ (evalAt4 S) p := by
  have h : evalAt4 S = fun p : ComplexVec n × ℂ =>
      ∑ i ∈ Finset.range (S.natDegree + 1), MvPolynomial.eval p.1 (S.coeff i) * p.2 ^ i := by
    funext p
    simp [evalAt4, Polynomial.eval₂_eq_sum_range]
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((analytic_at_mv_polynomial_eval6 (S.coeff i) p.1).comp analyticAt_fst).mul (analyticAt_snd.pow i)

private def tailHeadMap : ComplexVec (n + 1) →L[ℂ] ComplexVec n × ℂ :=
  (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).prod
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) 0)

private theorem tailHeadMap_apply (q : ComplexVec (n + 1)) : tailHeadMap q = (Fin.tail q, q 0) := rfl

theorem analyticAt_eval_tail (f : MvPolynomial (Fin n) ℂ) (q : ComplexVec (n + 1)) :
    AnalyticAt ℂ (fun q : ComplexVec (n + 1) => MvPolynomial.eval (Fin.tail q) f) q := by
  have ht : AnalyticAt ℂ (fun q : ComplexVec (n + 1) => Fin.tail q) q :=
    (ContinuousLinearMap.pi fun i : Fin n =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).analyticAt q
  exact (analytic_at_mv_polynomial_eval6 f (Fin.tail q)).comp ht

theorem analyticAt_eval_tail_head (S : Polynomial (MvPolynomial (Fin n) ℂ)) (q : ComplexVec (n + 1)) :
    AnalyticAt ℂ (fun q : ComplexVec (n + 1) => evalAt4 S (Fin.tail q, q 0)) q := by
  have h := (analyticAt_eval_params_vars S (tailHeadMap q)).comp (tailHeadMap.analyticAt q)
  simpa [Function.comp_def, tailHeadMap_apply] using h

theorem contDiffAt_eval_params_vars (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : ComplexVec n × ℂ) :
    ContDiffAt ℂ 1 (evalAt4 S) p :=
  (analyticAt_eval_params_vars S p).contDiffAt

theorem exists_nonzero_deriv_at_root (Z : PeriodRepresentation n) {ξ : ComplexVec n} {t : ℂ} (hΔ : MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0)
    (ht : evalAt4 Z.eqn (ξ, t) = 0) : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun s => evalAt4 Z.eqn (ξ, s)) c t := by
  set p := Z.eqn.map (MvPolynomial.eval ξ) with hp
  have he : ∀ s, evalAt4 Z.eqn (ξ, s) = p.eval s := fun s => by simp [evalAt4, hp, Polynomial.eval_map]
  refine ⟨p.derivative.eval t, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Z.hBezout4
    intro h0
    have h1 := congrArg (fun r => Polynomial.eval₂ (MvPolynomial.eval ξ) t r) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    have h2 : Polynomial.eval₂ (MvPolynomial.eval ξ) t Z.eqn = 0 := ht
    have h3 : Polynomial.eval₂ (MvPolynomial.eval ξ) t (Polynomial.derivative Z.eqn) = p.derivative.eval t := by
      rw [hp, Polynomial.derivative_map, Polynomial.eval_map]
    rw [h2, h3, h0] at h1
    exact hΔ (by simpa using h1.symm)
  · have : (fun s => evalAt4 Z.eqn (ξ, s)) = fun s => p.eval s := funext he
    rw [this]
    exact p.hasDerivAt t

end ArithmeticCore.Hyperbolic2.baseData21.BaseComparisonStep.AnalyticPolynomialFamiliesAndSimpleRoots
