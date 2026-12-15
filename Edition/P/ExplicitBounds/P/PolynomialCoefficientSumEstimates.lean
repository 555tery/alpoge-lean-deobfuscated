/- Reading edition
Bounds sums of absolute integer coefficients under addition, multiplication, finite
products, and powers, and controls partial derivatives using total degree.
-/

import P.ExplicitBounds.I.IntegerPolynomialCoefficientNorm
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ArithBounds.DifferentialSpecialization.PolynomialEstimates2
open MvPolynomial

namespace CoefficientSumBounds

variable {σ : Type}

theorem coeff_norm_eq_sum_of_support_subset6 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    ArithBounds.coeffL1Norm P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold ArithBounds.coeffL1Norm
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem coeff_l1_norm_zero : ArithBounds.coeffL1Norm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [ArithBounds.coeffL1Norm]

theorem coeff_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : ArithBounds.coeffL1Norm (P + Q) ≤ ArithBounds.coeffL1Norm P +
    ArithBounds.coeffL1Norm Q :=
    by
  classical
  rw [coeff_norm_eq_sum_of_support_subset6 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_norm_eq_sum_of_support_subset6 P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_norm_eq_sum_of_support_subset6 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeff_l1_norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ArithBounds.coeffL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ArithBounds.coeffL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_l1_norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_l1_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : ArithBounds.coeffL1Norm (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeff_l1_norm_zero]
  · simp [ArithBounds.coeffL1Norm, support_monomial, hc]

theorem coeff_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : ArithBounds.coeffL1Norm (P * Q) ≤ ArithBounds.coeffL1Norm P *
    ArithBounds.coeffL1Norm Q :=
    by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (coeff_l1_norm_sum_le _ _).trans ?_
  unfold ArithBounds.coeffL1Norm
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, coeff_l1_norm_monomial, Int.natAbs_mul]

theorem coeff_l1_norm_one : ArithBounds.coeffL1Norm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', coeff_l1_norm_monomial]
  rfl

theorem coeff_l1_norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ArithBounds.coeffL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ArithBounds.coeffL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_l1_norm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coeff_l1_norm_pow_le (P : MvPolynomial σ ℤ) (n : ℕ) : ArithBounds.coeffL1Norm (P ^ n) ≤ ArithBounds.coeffL1Norm P ^ n := by
  simpa using coeff_l1_norm_prod_le (Finset.range n) fun _ => P

theorem exponent_le_total_degree_of_mem_support2 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem total_degree_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem coeff_norm_pderiv_le2 (P : MvPolynomial σ ℤ) (i : σ) :
    ArithBounds.coeffL1Norm (pderiv i P) ≤ P.totalDegree * ArithBounds.coeffL1Norm P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, coeff_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (exponent_le_total_degree_of_mem_support2 P ha i)

variable {τ : Type}

end CoefficientSumBounds

end ArithBounds.DifferentialSpecialization.PolynomialEstimates2
