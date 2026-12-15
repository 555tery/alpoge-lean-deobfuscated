/- Reading edition
Studies a complexity measure for integer polynomials given by total degree plus the sum of
absolute coefficients, proving subadditivity, renaming, monomial, variable, and partial
derivative bounds.
-/

import P.Vojta.C.ComputablyBoundedSizeCalculus

noncomputable section

namespace ArithmeticCore.Vojta.IntPolyComplexity

open MvPolynomial
open scoped Classical

variable {σ τ : Type}

def coeffNorm11 (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem complexity_eq_degree_add_count (p : MvPolynomial σ ℤ) : polynomialSize3 p = p.totalDegree + coeffNorm11 p := rfl

theorem coeff_norm_eq_sum_of_support_subset12 (p : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    coeffNorm11 p = ∑ m ∈ S, (p.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm]; rfl

theorem coeff_norm_add_le13 (p q : MvPolynomial σ ℤ) : coeffNorm11 (p + q) ≤ coeffNorm11 p + coeffNorm11 q := by
  rw [coeff_norm_eq_sum_of_support_subset12 (p + q) support_add, coeff_norm_eq_sum_of_support_subset12 p (S :=
      p.support ∪ q.support) Finset.subset_union_left,
    coeff_norm_eq_sum_of_support_subset12 q (S := p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem coeff_count_neg (p : MvPolynomial σ ℤ) : coeffNorm11 (-p) = coeffNorm11 p := by
  rw [coeff_norm_eq_sum_of_support_subset12 (-p) (S := p.support) (by rw [support_neg])]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, Int.natAbs_neg]

theorem coeff_count_sub_le (p q : MvPolynomial σ ℤ) : coeffNorm11 (p - q) ≤ coeffNorm11 p + coeffNorm11 q := by
  rw [sub_eq_add_neg, ← coeff_count_neg q]
  exact coeff_norm_add_le13 _ _

theorem coeff_count_monomial (m : σ →₀ ℕ) (a : ℤ) : coeffNorm11 (monomial m a) = a.natAbs := by
  rw [coeff_norm_eq_sum_of_support_subset12 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem coeff_count_sum_le {κ : Type} (S : Finset κ) (f : κ → MvPolynomial σ ℤ) : coeffNorm11 (∑ i ∈ S,
    f i) ≤ ∑ i ∈ S, coeffNorm11 (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [coeffNorm11]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_norm_add_le13 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_count_X (i : σ) : coeffNorm11 (X i : MvPolynomial σ ℤ) = 1 := coeff_count_monomial _ _

theorem coeff_count_X_mul_X (i j : σ) : coeffNorm11 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  rw [X, X, monomial_mul_monomial, coeff_count_monomial]
  rfl

theorem coeff_count_rename_le (f : σ → τ) (p : MvPolynomial σ ℤ) : coeffNorm11 (rename f p) ≤ coeffNorm11 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact (coeff_count_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by rw [rename_monomial, coeff_count_monomial])

theorem complexity_rename_le (f : σ → τ) (p : MvPolynomial σ ℤ) : polynomialSize3 (rename f p) ≤ polynomialSize3 p :=
  Nat.add_le_add (totalDegree_rename_le f p) (coeff_count_rename_le f p)

theorem coeff_count_pderiv_le (i : σ) (p : MvPolynomial σ ℤ) : coeffNorm11 (pderiv i p) ≤ coeffNorm11 p * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (coeff_count_sum_le _ _).trans ?_
  rw [coeffNorm11, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, coeff_count_monomial, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i m).trans (le_totalDegree hm))

theorem complexity_sub_le (p q : MvPolynomial σ ℤ) : polynomialSize3 (p - q) ≤ polynomialSize3 p + polynomialSize3 q := by
  have h1 := totalDegree_sub p q
  have h2 := coeff_count_sub_le p q
  rw [complexity_eq_degree_add_count, complexity_eq_degree_add_count, complexity_eq_degree_add_count]
  omega

theorem complexity_X (i : σ) : polynomialSize3 (X i : MvPolynomial σ ℤ) = 2 := by rw [complexity_eq_degree_add_count,
    totalDegree_X, coeff_count_X]

theorem complexity_X_mul_X_le (i j : σ) : polynomialSize3 (X i * X j : MvPolynomial σ ℤ) ≤ 3 := by
  have h := totalDegree_mul (X i : MvPolynomial σ ℤ) (X j)
  rw [totalDegree_X, totalDegree_X] at h
  rw [complexity_eq_degree_add_count, coeff_count_X_mul_X]
  omega

end ArithmeticCore.Vojta.IntPolyComplexity
