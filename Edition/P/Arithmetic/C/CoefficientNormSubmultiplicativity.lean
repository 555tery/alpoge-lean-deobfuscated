/- Reading edition
Proves that the sum coefficient norm is submultiplicative over finite products, and the
supremum coefficient norm is too for nonarchimedean absolute values, by induction from the
two-factor case.
-/

module
public import P.Arithmetic.T.TangentFormMinorSupportingStatements

public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

private theorem coeff_sum_norm_eq_sum_of_support_subset (p : MvPolynomial σ K) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    coeffSumNorm v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

private theorem coeff_norm_nonneg2 (p : MvPolynomial σ K) : 0 ≤ coeffSumNorm v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

private theorem coeff_sup_norm_nonneg (p : MvPolynomial σ K) : 0 ≤ coeffSupNorm3 v p :=
  Real.iSup_nonneg fun _ => v.nonneg _

private theorem abs_coeff_le_coeff_sup_norm (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ coeffSupNorm3 v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact coeff_sup_norm_nonneg v p

private theorem coeff_sup_norm_le_of_forall (p : MvPolynomial σ K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ, v (p.coeff μ) ≤ c) : coeffSupNorm3 v p ≤ c :=
  Real.iSup_le (fun μ => h μ) hc

private theorem coeff_sum_norm_monomial (μ : σ →₀ ℕ) (c : K) : coeffSumNorm v (monomial μ c) = v c := by
  classical
  rw [coeff_sum_norm_eq_sum_of_support_subset v _ (support_monomial_subset (s := μ) (a := c)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]

private theorem coeff_sum_norm_add_le (p p' : MvPolynomial σ K) :
    coeffSumNorm v (p + p') ≤ coeffSumNorm v p + coeffSumNorm v p' := by
  classical
  rw [coeff_sum_norm_eq_sum_of_support_subset v _ support_add, coeff_sum_norm_eq_sum_of_support_subset v p Finset.subset_union_left,
    coeff_sum_norm_eq_sum_of_support_subset v p' Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

private theorem coeff_sum_norm_mul_le (p p' : MvPolynomial σ K) :
    coeffSumNorm v (p * p') ≤ coeffSumNorm v p * coeffSumNorm v p' := by
  classical
  have hProdBound : p * p' = ∑ α ∈ p.support, ∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β) := by
    conv_lhs => rw [p.as_sum, p'.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hZeroTerm : coeffSumNorm v (0 : MvPolynomial σ K) = 0 := by simp [coeffSumNorm]
  calc coeffSumNorm v (p * p')
      ≤ ∑ α ∈ p.support, coeffSumNorm v (∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β)) := by
        rw [hProdBound]; exact Finset.le_sum_of_subadditive _ hZeroTerm.le (coeff_sum_norm_add_le v) _ _
    _ ≤ ∑ α ∈ p.support, ∑ β ∈ p'.support, v (p.coeff α) * v (p'.coeff β) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (Finset.le_sum_of_subadditive _ hZeroTerm.le (coeff_sum_norm_add_le v) _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun β _ => by rw [coeff_sum_norm_monomial, map_mul]
    _ = coeffSumNorm v p * coeffSumNorm v p' := by rw [coeffSumNorm, coeffSumNorm, Finset.sum_mul_sum]

private theorem coeff_sup_norm_mul_le (hWitness : IsNonarchimedean v) (p p' : MvPolynomial σ K) :
    coeffSupNorm3 v (p * p') ≤ coeffSupNorm3 v p * coeffSupNorm3 v p' := by
  classical
  have hc := mul_nonneg (coeff_sup_norm_nonneg v p) (coeff_sup_norm_nonneg v p')
  refine coeff_sup_norm_le_of_forall v _ hc fun μ => ?_
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun x => v x ≤ coeffSupNorm3 v p * coeffSupNorm3 v p') ?_ ?_ ?_
  · exact fun a b ha hb => (hWitness a b).trans (max_le ha hb)
  · rw [map_zero]; exact hc
  · intro x _
    rw [map_mul]
    exact mul_le_mul (abs_coeff_le_coeff_sup_norm v p _) (abs_coeff_le_coeff_sup_norm v p' _) (v.nonneg _) (coeff_sup_norm_nonneg v p)

private theorem coeff_sum_norm_one : coeffSumNorm v (1 : MvPolynomial σ K) = 1 := by
  rw [← C_1, C_apply, coeff_sum_norm_monomial, map_one]

private theorem coeff_sup_norm_one_le : coeffSupNorm3 v (1 : MvPolynomial σ K) ≤ 1 := by
  classical
  refine coeff_sup_norm_le_of_forall v _ zero_le_one fun μ => ?_
  rw [coeff_one]
  split_ifs <;> simp

theorem coeff_norm_prod_submult : CoeffNormProdSubmult := by
  intro K _ v σ α s f
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [coeff_sum_norm_one], fun _ => by simpa using coeff_sup_norm_one_le v⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨(coeff_sum_norm_mul_le v _ _).trans (mul_le_mul_of_nonneg_left ih.1 (coeff_norm_nonneg2 v _)), fun hWitness => ?_⟩
    exact (coeff_sup_norm_mul_le v hWitness _ _).trans (mul_le_mul_of_nonneg_left (ih.2 hWitness) (coeff_sup_norm_nonneg v _))

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
