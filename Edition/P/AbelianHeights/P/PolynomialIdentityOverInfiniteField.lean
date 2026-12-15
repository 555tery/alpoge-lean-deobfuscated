/- Reading edition
Proves two polynomials over a k-algebra agreeing at all k-points are equal, by applying
linear functionals to coefficients and using the infinite-field polynomial identity
principle.
-/

module
public import P.AbelianHeights.D.DeterminantMinorAndFrameStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

private noncomputable def mapCoeffsByFunctional {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) : MvPolynomial σ k :=
  ∑ m ∈ R.support, monomial m (f (R.coeff m))

private lemma coeff_mapCoeffsByFunctional {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (m : σ →₀ ℕ) :
    (mapCoeffsByFunctional f R).coeff m = f (R.coeff m) := by
  classical
  rw [mapCoeffsByFunctional, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

private lemma eval_mapCoeffsByFunctional {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (t : σ → k) :
    eval t (mapCoeffsByFunctional f R) = f (eval (fun i => algebraMap k G (t i)) R) := by
  rw [mapCoeffsByFunctional, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem eq_of_eval_eq_infinite_field : polyEqOfEvalEqInfinite := by
  intro k G σ _ _ _ _ P Q h
  rw [← sub_eq_zero]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun f => ?_
  have hf : mapCoeffsByFunctional f (P - Q) = 0 := MvPolynomial.funext fun t => by
    rw [eval_mapCoeffsByFunctional, map_sub, h t, sub_self, map_zero, map_zero]
  simpa [coeff_mapCoeffsByFunctional] using congrArg (fun R => R.coeff m) hf

end ArithmeticCore.AbelianHeights2.SlotRelation
