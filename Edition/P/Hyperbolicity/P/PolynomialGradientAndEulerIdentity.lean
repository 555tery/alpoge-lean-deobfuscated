/- Reading edition
Computes strict derivatives of multivariable polynomials through their gradient, shows
gradients of homogeneous polynomials scale with degree d − 1, and proves the Euler
identity ∇p(y)·y = d·p(y).
-/

import P.Hyperbolicity.S.SmoothConeHolomorphicDiskFrames

noncomputable section

open Filter Topology

namespace ArithmeticCore.Hyperbolic2.PolynomialGradientEuler

variable {N : ℕ}

private theorem hasStrictFDerivAt_mvPolynomial_eval (p : MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    HasStrictFDerivAt (fun z : ComplexVec N => MvPolynomial.eval z p)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i p) •
        (ContinuousLinearMap.proj i : ComplexVec N →L[ℂ] ℂ)) y := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasStrictFDerivAt_const (𝕜 := ℂ) a y
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasStrictFDerivAt (fun z : ComplexVec N => z i) (ContinuousLinearMap.proj i : ComplexVec N →L[ℂ] ℂ) y :=
      (ContinuousLinearMap.proj i : ComplexVec N →L[ℂ] ℂ).hasStrictFDerivAt
    convert hp.mul hX using 1
    · funext z; simp
    · ext v
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Finset.mul_sum, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)

theorem hasStrictFDerivAt_eval (p : MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    ∃ L : ComplexVec N →L[ℂ] ℂ, HasStrictFDerivAt (fun z : ComplexVec N => MvPolynomial.eval z p) L y ∧
      ∀ v, L v = evalGradient p y ⬝ᵥ v := by
  refine ⟨_, hasStrictFDerivAt_mvPolynomial_eval p y, fun v => ?_⟩
  simp [evalGradient, dotProduct]

theorem analytic_at_mv_polynomial_eval7 (p : MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    AnalyticAt ℂ (fun z : ComplexVec N => MvPolynomial.eval z p) y :=
  AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (ComplexVec N)) p y (Set.mem_univ y)

theorem eval_smul_of_is_homogeneous17 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : ComplexVec N) :
    MvPolynomial.eval (c • y) p = c ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg := hp (MvPolynomial.mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, s i = d := by
    rw [← hdeg]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring

theorem gradient_smul_of_isHomogeneous {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : ComplexVec N) :
    evalGradient p (c • y) = c ^ (d - 1) • evalGradient p y := by
  funext i
  simp only [evalGradient, Pi.smul_apply, smul_eq_mul]
  exact eval_smul_of_is_homogeneous17 hp.pderiv c y

theorem gradient_dot_self_eq_degree_mul_eval {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (y : ComplexVec N) :
    evalGradient p y ⬝ᵥ y = d * MvPolynomial.eval y p := by
  have h := congrArg (MvPolynomial.eval y) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at h
  rw [← h]
  simp [evalGradient, dotProduct, mul_comm]

end ArithmeticCore.Hyperbolic2.PolynomialGradientEuler
