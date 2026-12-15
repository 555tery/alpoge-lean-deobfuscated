/- Reading edition
Defines the evaluated polynomial Jacobian, proves its continuity and derives the chain
rule and analyticity of polynomial families along complex curves.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.PolynomialJacobianCalculus

open MvPolynomial

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def jacobianMatrix5 (P : ι → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) : Matrix ι (Fin N) ℂ :=
  Matrix.of fun m i => eval y (pderiv i (P m))

theorem continuous_polynomial_eval (p : MvPolynomial (Fin N) ℂ) : Continuous fun y : ComplexVec N => eval y p :=
  MvPolynomial.continuous_eval p

omit [Fintype ι] in
theorem continuous_polynomial_jacobian (P : ι → MvPolynomial (Fin N) ℂ) : Continuous (jacobianMatrix5 P) :=
  continuous_pi fun m => continuous_pi fun i => continuous_polynomial_eval (pderiv i (P m))

theorem has_deriv_at_eval_along_curve (p : MvPolynomial (Fin N) ℂ) {X : ℂ → ComplexVec N} {V : ComplexVec N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s => eval (X s) p) (evalGradient p (X t) ⬝ᵥ V) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : evalGradient (C a) (X t) ⬝ᵥ V = 0 := by
      unfold evalGradient
      simp [dotProduct]
    simp only [eval_C, e]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp [evalGradient, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => X s j) (V j) t := hasDerivAt_pi.1 h j
    simp only [map_mul, eval_X]
    convert hp.mul hj using 1
    simp only [evalGradient, dotProduct, pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    simp [apply_ite (eval (X t)), mul_comm, mul_left_comm]

omit [Fintype ι] in
theorem has_deriv_at_polynomial_family (P : ι → MvPolynomial (Fin N) ℂ) {X : ℂ → ComplexVec N} {V : ComplexVec N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s m => eval (X s) (P m)) (jacobianMatrix5 P (X t) *ᵥ V) t :=
  hasDerivAt_pi.2 fun m => has_deriv_at_eval_along_curve (P m) h

theorem analyticAt_polynomial_array_eval (P : κ → ι → MvPolynomial (Fin N) ℂ) {X : ℂ → ComplexVec N} {z : ℂ}
    (h : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun s a m => eval (X s) (P a m)) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_analyticAt] with s hs
  exact (hasDerivAt_pi.2 fun a => has_deriv_at_polynomial_family (P a) hs.differentiableAt.hasDerivAt).differentiableAt

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.PolynomialJacobianCalculus
