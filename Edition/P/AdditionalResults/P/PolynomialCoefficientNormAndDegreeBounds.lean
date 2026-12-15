/- Reading edition
Proves coefficient norm and total degree bounds for sums, products, partial derivatives,
and substitutions of multivariate integer polynomials by expanding them into monomials.
-/

import Mathlib
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.G

namespace Bounds20

open MvPolynomial

variable {σ τ : Type}

theorem coeff_norm_eq_sum_of_support_subset8 (f : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : f.support ⊆ S) : mvPolynomialCoeffNorm f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold mvPolynomialCoeffNorm
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm]
  rfl

theorem coeffNorm_add_le9 (f g : MvPolynomial σ ℤ) : mvPolynomialCoeffNorm (f + g) ≤ mvPolynomialCoeffNorm f + mvPolynomialCoeffNorm g := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset8 (f + g) (f.support ∪ g.support) support_add,
    coeff_norm_eq_sum_of_support_subset8 f (f.support ∪ g.support) Finset.subset_union_left,
    coeff_norm_eq_sum_of_support_subset8 g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem coeff_norm_sum_le7 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvPolynomialCoeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvPolynomialCoeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvPolynomialCoeffNorm]
  | insert a s isUnit_of_commutesWithCalc ih =>
    rw [Finset.sum_insert isUnit_of_commutesWithCalc, Finset.sum_insert isUnit_of_commutesWithCalc]
    exact (coeffNorm_add_le9 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_norm_monomial4 (m : σ →₀ ℕ) (c : ℤ) : mvPolynomialCoeffNorm (monomial m c) = c.natAbs := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset8 _ {m} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

theorem coeff_norm_mul_le4 (f g : MvPolynomial σ ℤ) : mvPolynomialCoeffNorm (f * g) ≤ mvPolynomialCoeffNorm f * mvPolynomialCoeffNorm g := by
  have e : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e]
  refine (coeff_norm_sum_le7 _ _).trans ?_
  unfold mvPolynomialCoeffNorm
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (coeff_norm_sum_le7 _ _).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [coeff_norm_monomial4, Int.natAbs_mul]

theorem coeff_norm_one_le2 : mvPolynomialCoeffNorm (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [one_def, coeff_norm_monomial4]
  rfl

theorem coeff_norm_const (c : ℤ) : mvPolynomialCoeffNorm (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, coeff_norm_monomial4]

theorem coeff_norm_pow_le3 (f : MvPolynomial σ ℤ) (n : ℕ) : mvPolynomialCoeffNorm (f ^ n) ≤ mvPolynomialCoeffNorm f ^ n := by
  induction n with
  | zero => simpa using (coeff_norm_one_le2 (σ := σ))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_norm_mul_le4 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeff_norm_prod_le4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvPolynomialCoeffNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvPolynomialCoeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coeff_norm_one_le2 (σ := σ))
  | insert a s isUnit_of_commutesWithCalc ih =>
    rw [Finset.prod_insert isUnit_of_commutesWithCalc, Finset.prod_insert isUnit_of_commutesWithCalc]
    exact (coeff_norm_mul_le4 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem le_sum2 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem sum_exponents_sub_le (m n : σ →₀ ℕ) :
    ((m - n : σ →₀ ℕ).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  show ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j ≤ ∑ j ∈ m.support, m j
  calc ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j
      ≤ ∑ j ∈ m.support, (m - n : σ →₀ ℕ) j :=
        Finset.sum_le_sum_of_subset Finsupp.support_tsub
    _ ≤ ∑ j ∈ m.support, m j :=
        Finset.sum_le_sum fun j _ => by
          rw [Finsupp.tsub_apply]
          exact Nat.sub_le _ _

end Bounds20

open MvPolynomial Bounds20

theorem polynomial_sum_bounds : PolynomialSumBounds := by
  intro σ ι s f
  exact ⟨coeff_norm_sum_le7 s f, totalDegree_finsetSum s f⟩

theorem polynomial_product_bounds : PolynomialProductBounds := by
  intro σ f g
  exact ⟨coeff_norm_mul_le4 f g, totalDegree_mul f g⟩

theorem polynomial_partial_derivative_bounds : PolynomialPartialDerivativeBounds := by
  intro σ i f
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine ⟨(coeff_norm_sum_le7 _ _).trans ?_, ?_⟩
  · rw [show mvPolynomialCoeffNorm f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [coeff_norm_monomial4, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((le_sum2 m i).trans (le_totalDegree hm))
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans ((sum_exponents_sub_le m (Finsupp.single i 1)).trans (le_totalDegree hm))

theorem polynomial_substitution_bounds : PolynomialSubstitutionBounds := by
  intro σ τ f lam
  have e : bind₁ lam f = ∑ m ∈ f.support, C (f.coeff m) * ∏ i ∈ m.support, lam i ^ m i := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [bind₁_monomial]
  rw [e]
  refine ⟨fun M hM hEntryBound => (coeff_norm_sum_le7 _ _).trans ?_, fun hArg => ?_⟩
  · rw [show mvPolynomialCoeffNorm f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (coeff_norm_mul_le4 _ _).trans ?_
    rw [coeff_norm_const]
    refine Nat.mul_le_mul_left _ ?_
    calc mvPolynomialCoeffNorm (∏ i ∈ m.support, lam i ^ m i)
        ≤ ∏ i ∈ m.support, mvPolynomialCoeffNorm (lam i ^ m i) := coeff_norm_prod_le4 _ _
      _ ≤ ∏ i ∈ m.support, M ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (coeff_norm_pow_le3 _ _).trans (Nat.pow_le_pow_left (hEntryBound i) _))
      _ = M ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M ^ f.totalDegree := Nat.pow_le_pow_right hM (le_totalDegree hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (lam i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hArg i))
      _ ≤ f.totalDegree := le_totalDegree hm

end CyclicIsogenyBounds.G
