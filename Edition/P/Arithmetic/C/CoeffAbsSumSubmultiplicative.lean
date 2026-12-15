/- Reading edition
Proves that the sum of absolute values of coefficients of an integer multivariate
polynomial is submultiplicative, by expanding the product over supports and using
subadditivity and monomial bounds.
-/

module
public import P.Arithmetic.P.PolynomialSizeEstimateStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6.ExplicitInequalities2.Sized2

open MvPolynomial

namespace CoeffAbsSumSubmultiplicative

private lemma coeffAbsSum_eq_sum_of_support_subset5 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    coeffAbsSum P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold coeffAbsSum
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [MvPolynomial.notMem_support_iff.mp ha]

private lemma coeffAbsSum_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffAbsSum (P + Q) ≤ coeffAbsSum P + coeffAbsSum Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [coeffAbsSum_eq_sum_of_support_subset5 (P + Q) (MvPolynomial.support_add),
    coeffAbsSum_eq_sum_of_support_subset5 P hP, coeffAbsSum_eq_sum_of_support_subset5 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (congrArg Int.natAbs (by simp : (P + Q).coeff a = P.coeff a + Q.coeff a)).le.trans
    (Int.natAbs_add_le _ _)

private lemma coeffAbsSum_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffAbsSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffAbsSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffAbsSum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffAbsSum_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma coeffAbsSum_monomial_le3 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeffAbsSum (monomial m c) ≤ c.natAbs := by
  classical
  unfold coeffAbsSum
  rw [MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simp

end CoeffAbsSumSubmultiplicative

open CoeffAbsSumSubmultiplicative in
theorem coeffAbsSum_mul_le3 : CoeffAbsSumSubmultiplicative := by
  intro σ P Q
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  calc coeffAbsSum (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, coeffAbsSum (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        coeffAbsSum_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (coeffAbsSum_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Int.natAbs_mul]
        exact coeffAbsSum_monomial_le3 _ _
    _ = coeffAbsSum P * coeffAbsSum Q := by
        rw [coeffAbsSum, coeffAbsSum, Finset.sum_mul_sum]

end ArithmeticCore.Heights6.ExplicitInequalities2.Sized2
