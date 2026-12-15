/- Reading edition
Develops the coefficient ℓ¹ norm of integer multivariate polynomials, proving
subadditivity, submultiplicativity, derivative and substitution bounds, and deduces that
small polynomials stay small under composition.
-/

module
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial

namespace SmallPolynomialEstimates

variable {σ : Type}

theorem coeff_l1_norm_eq_sum_of_support_subset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    coeffNatAbsSum5 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold coeffNatAbsSum5
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem coeff_l1_norm_zero : coeffNatAbsSum5 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffNatAbsSum5]

theorem coeff_l1_norm_neg (P : MvPolynomial σ ℤ) : coeffNatAbsSum5 (-P) = coeffNatAbsSum5 P := by
  simp [coeffNatAbsSum5, support_neg, Int.natAbs_neg]

theorem coeff_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P + Q) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    coeff_l1_norm_eq_sum_of_support_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_l1_norm_eq_sum_of_support_subset Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeff_l1_norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNatAbsSum5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_l1_norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_l1_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : coeffNatAbsSum5 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeff_l1_norm_zero]
  · simp [coeffNatAbsSum5, support_monomial, hc]

theorem coeff_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P * Q) ≤ coeffNatAbsSum5 P * coeffNatAbsSum5 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (coeff_l1_norm_sum_le _ _).trans ?_
  unfold coeffNatAbsSum5
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, coeff_l1_norm_monomial, Int.natAbs_mul]

theorem coeff_l1_norm_one : coeffNatAbsSum5 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', coeff_l1_norm_monomial]
  rfl

theorem coeff_l1_norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffNatAbsSum5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_l1_norm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coeff_l1_norm_pow_le (P : MvPolynomial σ ℤ) (n : ℕ) : coeffNatAbsSum5 (P ^ n) ≤ coeffNatAbsSum5 P ^ n := by
  simpa using coeff_l1_norm_prod_le (Finset.range n) fun _ => P

theorem exponent_le_total_degree_of_mem_support8 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem total_degree_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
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

theorem coeff_l1_norm_pderiv_le4 (P : MvPolynomial σ ℤ) (i : σ) :
    coeffNatAbsSum5 (pderiv i P) ≤ P.totalDegree * coeffNatAbsSum5 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, coeff_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (exponent_le_total_degree_of_mem_support8 P ha i)

variable {τ : Type}

theorem subst_monomial_degree_and_coeff_l1_norm_le {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, Small2 X b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      coeffNatAbsSum5 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * X ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc coeffNatAbsSum5 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ coeffNatAbsSum5 (C (P.coeff d)) * coeffNatAbsSum5 (∏ i ∈ d.support, Q i ^ d i) := coeff_l1_norm_mul_le _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, X ^ (b * d i) := by
        rw [C_apply, coeff_l1_norm_monomial]
        refine Nat.mul_le_mul_left _ ((coeff_l1_norm_prod_le _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (coeff_l1_norm_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * X ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (Nat.mul_le_mul_left _ hsum))

theorem small_aeval {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (Q : σ → MvPolynomial τ ℤ)
    (hP : Small2 X a P) (hQ : ∀ i, Small2 X b (Q i)) : Small2 X (a + a * b) (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (subst_monomial_degree_and_coeff_l1_norm_le hX P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc coeffNatAbsSum5 (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * X ^ (a * b) :=
          (coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => (subst_monomial_degree_and_coeff_l1_norm_le hX P hP.1 Q hQ hd).2)
      _ = coeffNatAbsSum5 P * X ^ (a * b) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hP.2
      _ = X ^ (a + a * b) := (pow_add _ _ _).symm

end SmallPolynomialEstimates

open SmallPolynomialEstimates in
theorem small_poly_closure2 : SmallPolynomialProperties := by
  intro σ X a b P P' hX
  have hX1 : 1 ≤ X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩ hab
    exact ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(totalDegree_neg P).le.trans h1, (coeff_l1_norm_neg P).le.trans h2⟩
  · rintro ⟨h1, h2⟩ ⟨hDegLe52, h2'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max h1 hDegLe52).trans (Nat.le_succ _)), ?_⟩
    calc coeffNatAbsSum5 (P + P') ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 P' := coeff_l1_norm_add_le _ _
      _ ≤ X ^ max a b + X ^ max a b :=
        Nat.add_le_add (h2.trans (Nat.pow_le_pow_right hX1 (le_max_left _ _)))
          (h2'.trans (Nat.pow_le_pow_right hX1 (le_max_right _ _)))
      _ = 2 * X ^ max a b := by ring
      _ ≤ X * X ^ max a b := Nat.mul_le_mul_right _ hX
      _ = X ^ (max a b + 1) := by ring
  · rintro ⟨h1, h2⟩ ⟨hDegLe52, h2'⟩
    exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h1 hDegLe52),
      (coeff_l1_norm_mul_le _ _).trans ((Nat.mul_le_mul h2 h2').trans_eq (pow_add _ _ _).symm)⟩
  · rintro i ⟨h1, h2⟩
    refine ⟨(total_degree_pderiv_le P i).trans (h1.trans (by omega)), ?_⟩
    calc coeffNatAbsSum5 (pderiv i P) ≤ P.totalDegree * coeffNatAbsSum5 P := coeff_l1_norm_pderiv_le4 P i
      _ ≤ X ^ b * X ^ b := Nat.mul_le_mul (h1.trans (Nat.lt_pow_self hX).le) h2
      _ = X ^ (2 * b) := by ring
  · intro τ Q hP hQ
    exact small_aeval hX1 P Q hP hQ

end ArithmeticCore.UniformSelection.PolyNorms
