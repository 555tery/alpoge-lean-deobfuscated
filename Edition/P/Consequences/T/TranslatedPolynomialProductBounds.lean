/- Reading edition
Proves the exact degree and bounds the sum of absolute coefficients of a product of
equally spaced translates using submultiplicativity of the coefficient norm.
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

private def coeffL1Norm2 (g : ℤ[X]) : ℤ := ∑ i ∈ g.support, |g.coeff i|

private lemma coeff_l1_norm_eq_sum_of_subset (g : ℤ[X]) {s : Finset ℕ} (h : g.support ⊆ s) :
    coeffL1Norm2 g = ∑ i ∈ s, |g.coeff i| := by
  unfold coeffL1Norm2
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

private lemma coeff_l1_norm_nonneg (g : ℤ[X]) : 0 ≤ coeffL1Norm2 g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma coeff_l1_norm_monomial2 (n : ℕ) (a : ℤ) : coeffL1Norm2 (monomial n a) = |a| := by
  rw [coeff_l1_norm_eq_sum_of_subset _ (support_monomial_subset n a), Finset.sum_singleton,
    coeff_monomial_same]

private lemma coeff_l1_norm_add_le2 (g h : ℤ[X]) :
    coeffL1Norm2 (g + h) ≤ coeffL1Norm2 g + coeffL1Norm2 h := by
  classical
  rw [coeff_l1_norm_eq_sum_of_subset _ (support_add (p := g) (q := h)),
    coeff_l1_norm_eq_sum_of_subset g Finset.subset_union_left,
    coeff_l1_norm_eq_sum_of_subset h Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

private lemma coeff_l1_norm_sum_le2 {ι : Type*} (t : Finset ι) (F : ι → ℤ[X]) :
    coeffL1Norm2 (∑ k ∈ t, F k) ≤ ∑ k ∈ t, coeffL1Norm2 (F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [coeffL1Norm2]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeff_l1_norm_add_le2 _ _).trans (by linarith)

private lemma coeff_l1_norm_mul_le2 (g h : ℤ[X]) :
    coeffL1Norm2 (g * h) ≤ coeffL1Norm2 g * coeffL1Norm2 h := by
  rw [mul_eq_sum_sum]
  refine (coeff_l1_norm_sum_le2 _ _).trans ?_
  rw [coeffL1Norm2, coeffL1Norm2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.sum_def]
  refine (coeff_l1_norm_sum_le2 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_l1_norm_monomial2, abs_mul]

private lemma coeff_l1_norm_pow_le2 (g : ℤ[X]) (n : ℕ) :
    coeffL1Norm2 (g ^ n) ≤ coeffL1Norm2 g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, ← monomial_zero_left, coeff_l1_norm_monomial2, abs_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_l1_norm_mul_le2 _ _).trans
      (mul_le_mul_of_nonneg_right ih (coeff_l1_norm_nonneg g))

private lemma coeff_l1_norm_prod_le2 (J : ℕ) (F : ℕ → ℤ[X]) :
    coeffL1Norm2 (∏ i ∈ range J, F i) ≤ ∏ i ∈ range J, coeffL1Norm2 (F i) := by
  induction J with
  | zero => rw [prod_range_zero, prod_range_zero, ← C_1, ← monomial_zero_left,
      coeff_l1_norm_monomial2, abs_one]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (coeff_l1_norm_mul_le2 _ _).trans
      (mul_le_mul_of_nonneg_right ih (coeff_l1_norm_nonneg _))

private lemma coeff_l1_norm_translate_le (f : ℤ[X]) (H : ℕ) (hf : ∀ i, |f.coeff i| ≤ (H : ℤ))
    {c : ℤ} (hc : 0 ≤ c) :
    coeffL1Norm2 (f.comp (X + C c)) ≤ (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by
  have hXC : coeffL1Norm2 (X + C c) ≤ 1 + c := by
    refine (coeff_l1_norm_add_le2 _ _).trans (le_of_eq ?_)
    rw [← monomial_one_one_eq_X, ← monomial_zero_left, coeff_l1_norm_monomial2,
      coeff_l1_norm_monomial2, abs_one, abs_of_nonneg hc]
  have h1 : (1 : ℤ) ≤ 1 + c := by linarith
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine (coeff_l1_norm_sum_le2 _ _).trans ?_
  calc ∑ j ∈ f.support, coeffL1Norm2 (C (f.coeff j) * (X + C c) ^ j)
      ≤ ∑ j ∈ f.support, (H : ℤ) * (1 + c) ^ f.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine (coeff_l1_norm_mul_le2 _ _).trans ?_
        rw [← monomial_zero_left, coeff_l1_norm_monomial2]
        refine mul_le_mul (hf j) ?_ (coeff_l1_norm_nonneg _) (Nat.cast_nonneg _)
        exact ((coeff_l1_norm_pow_le2 _ _).trans
          (pow_le_pow_left₀ (coeff_l1_norm_nonneg _) hXC j)).trans
          (pow_le_pow_right₀ h1 (le_natDegree_of_mem_supp j hj))
    _ = (f.support.card : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (f.natDegree + 1 : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        have := Finset.card_le_card (supp_subset_range_natDegree_succ (p := f))
        rw [card_range] at this
        exact_mod_cast this
    _ = (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by ring

private lemma translate_ne_zero_and_nat_degree (f : ℤ[X]) (hf : f ≠ 0) (c : ℤ) :
    f.comp (X + C c) ≠ 0 ∧ (f.comp (X + C c)).natDegree = f.natDegree := by
  refine ⟨fun h => ?_, by rw [natDegree_comp, natDegree_X_add_C, mul_one]⟩
  have hlc := leadingCoeff_comp (p := f) (q := X + C c) (by rw [natDegree_X_add_C]; omega)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hlc
  exact leadingCoeff_ne_zero.mpr hf hlc.symm

theorem translate_product_degree_and_norm : ShiftedProductSizeBound := by
  intro f H J l hf hH
  have hdeg : (translatedPolynomialProduct f J l).natDegree = J * f.natDegree := by
    unfold translatedPolynomialProduct
    rw [natDegree_prod _ _ fun i _ => (translate_ne_zero_and_nat_degree f hf _).1]
    simp_rw [(translate_ne_zero_and_nat_degree f hf _).2]
    rw [sum_const, card_range, smul_eq_mul]
  refine ⟨hdeg, ?_⟩
  have hsum : ∑ i ∈ range (J * f.natDegree + 1), |((translatedPolynomialProduct f J l).coeff i : ℝ)| =
      ((coeffL1Norm2 (translatedPolynomialProduct f J l) : ℤ) : ℝ) := by
    rw [coeff_l1_norm_eq_sum_of_subset _ (hdeg ▸ supp_subset_range_natDegree_succ), Int.cast_sum]
    simp_rw [Int.cast_abs]
  rw [hsum]
  have hbound :
      coeffL1Norm2 (translatedPolynomialProduct f J l) ≤ (translatedProductHeight f.natDegree H J l : ℤ) := by
    unfold translatedPolynomialProduct translatedProductHeight
    refine (coeff_l1_norm_prod_le2 _ _).trans ?_
    calc ∏ i ∈ range J, coeffL1Norm2 (f.comp (X + C ((i * l : ℕ) : ℤ)))
        ≤ ∏ _i ∈ range J,
            ((f.natDegree + 1) * H * ((J * l : ℕ) + 1) ^ f.natDegree : ℤ) := by
          refine Finset.prod_le_prod₀ (fun i _ => coeff_l1_norm_nonneg _) fun i hi => ?_
          refine (coeff_l1_norm_translate_le f H hH (Nat.cast_nonneg _)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [add_comm (1 : ℤ)]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : i * l ≤ J * l := Nat.mul_le_mul_right _ (mem_range.mp hi).le
          have : ((i * l : ℕ) : ℤ) ≤ ((J * l : ℕ) : ℤ) := by exact_mod_cast this
          linarith
      _ = _ := by rw [prod_const, card_range]; push_cast; ring
  exact_mod_cast hbound

end ArithmeticResults.PolynomialSieveBounds
