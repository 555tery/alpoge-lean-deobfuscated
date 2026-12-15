/- Reading edition
Proves that the sum of absolute values of coefficients of integer multivariate polynomials
is subadditive, by rewriting both sums over the union of supports.
-/

module
public import P.Arithmetic.P.PolynomialSizeEstimateStatements

@[expose] public section

namespace ArithmeticCore.Heights6.ExplicitInequalities2.Sized2

open MvPolynomial

private lemma coeffAbsSum_eq_sum_of_support_subset4 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    coeffAbsSum P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold coeffAbsSum
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

theorem coeffAbsSum_add_subadditive : CoeffAbsSumSubadditive := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [coeffAbsSum_eq_sum_of_support_subset4 (P + Q) (MvPolynomial.support_add),
    coeffAbsSum_eq_sum_of_support_subset4 P hP, coeffAbsSum_eq_sum_of_support_subset4 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _

end ArithmeticCore.Heights6.ExplicitInequalities2.Sized2
