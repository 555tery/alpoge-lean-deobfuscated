/- Reading edition
Develops coefficient norm and total degree bounds for integer polynomials and verifies
weighted homogeneity of the auxiliary forms and leading polynomial.
-/

import P.Arithmetic.E.ExplicitAbcWittFormDefinitions

open scoped BigOperators
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial

namespace ConstraintPolynomialBounds

section AuxiliaryConstruction
variable {σ : Type}

def coeffL1Norm4 (f : MvPolynomial σ ℤ) : ℤ := ∑ a ∈ f.support, |f.coeff a|

theorem coeff_l1_norm_nonneg2 (f : MvPolynomial σ ℤ) : 0 ≤ coeffL1Norm4 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_l1_norm_eq_sum_of_support_subset4 (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    coeffL1Norm4 f = ∑ a ∈ s, |f.coeff a| :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, abs_zero]

theorem abs_coeff_le_coeff_l1_norm (f : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : |f.coeff a| ≤ coeffL1Norm4 f := by
  by_cases h : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a => |f.coeff a|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact coeff_l1_norm_nonneg2 f

theorem coeff_l1_norm_zero2 : coeffL1Norm4 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffL1Norm4]

theorem coeff_l1_norm_add_le6 (f g : MvPolynomial σ ℤ) : coeffL1Norm4 (f + g) ≤ coeffL1Norm4 f + coeffL1Norm4 g := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset4 (f + g) support_add, coeff_l1_norm_eq_sum_of_support_subset4 f Finset.subset_union_left,
    coeff_l1_norm_eq_sum_of_support_subset4 g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _

theorem coeff_l1_norm_neg2 (f : MvPolynomial σ ℤ) : coeffL1Norm4 (-f) = coeffL1Norm4 f := by
  simp [coeffL1Norm4, support_neg]

theorem coeff_l1_norm_sub_le2 (f g : MvPolynomial σ ℤ) : coeffL1Norm4 (f - g) ≤ coeffL1Norm4 f + coeffL1Norm4 g := by
  rw [sub_eq_add_neg, ← coeff_l1_norm_neg2 g]
  exact coeff_l1_norm_add_le6 f (-g)

theorem coeff_l1_norm_monomial_le2 (s : σ →₀ ℕ) (c : ℤ) : coeffL1Norm4 (monomial s c) ≤ |c| := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset4 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem coeff_l1_norm_one_le : coeffL1Norm4 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  have h := coeff_l1_norm_monomial_le2 (0 : σ →₀ ℕ) (1 : ℤ)
  rwa [← C_apply, map_one, abs_one] at h

theorem coeff_l1_norm_sum_le6 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    coeffL1Norm4 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, coeffL1Norm4 (g i) :=
  Finset.le_sum_of_subadditive coeffL1Norm4 coeff_l1_norm_zero2.le coeff_l1_norm_add_le6 s g

theorem coeff_l1_norm_mul_le3 (f g : MvPolynomial σ ℤ) : coeffL1Norm4 (f * g) ≤ coeffL1Norm4 f * coeffL1Norm4 g := by
  have h : f * g = ∑ x ∈ f.support, ∑ y ∈ g.support, monomial (x + y) (f.coeff x * g.coeff y) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => monomial_mul
  rw [h, coeffL1Norm4, coeffL1Norm4, Finset.sum_mul]
  refine (coeff_l1_norm_sum_le6 _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [show coeffL1Norm4 g = ∑ y ∈ g.support, |g.coeff y| from rfl, Finset.mul_sum]
  refine (coeff_l1_norm_sum_le6 _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  exact (coeff_l1_norm_monomial_le2 _ _).trans (abs_mul _ _).le

theorem coeff_norm_mul_le_of_le3 {f g : MvPolynomial σ ℤ} {a b : ℤ} (hf : coeffL1Norm4 f ≤ a) (hg : coeffL1Norm4 g ≤ b) :
    coeffL1Norm4 (f * g) ≤ a * b :=
  (coeff_l1_norm_mul_le3 f g).trans (mul_le_mul hf hg (coeff_l1_norm_nonneg2 g) ((coeff_l1_norm_nonneg2 f).trans hf))

theorem coeff_l1_norm_pow_le3 (f : MvPolynomial σ ℤ) (n : ℕ) : coeffL1Norm4 (f ^ n) ≤ coeffL1Norm4 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact coeff_l1_norm_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_l1_norm_mul_le3 _ _).trans (mul_le_mul_of_nonneg_right ih (coeff_l1_norm_nonneg2 f))

theorem coeff_norm_pow_le_of_le3 {f : MvPolynomial σ ℤ} {a : ℤ} (hf : coeffL1Norm4 f ≤ a) (n : ℕ) :
    coeffL1Norm4 (f ^ n) ≤ a ^ n :=
  (coeff_l1_norm_pow_le3 f n).trans (pow_le_pow_left₀ (coeff_l1_norm_nonneg2 f) hf n)

theorem coeff_l1_norm_prod_le3 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    coeffL1Norm4 (∏ i ∈ s, g i) ≤ ∏ i ∈ s, coeffL1Norm4 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact coeff_l1_norm_one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact coeff_norm_mul_le_of_le3 le_rfl ih

theorem total_degree_mul_le_of_le2 {f g : MvPolynomial σ ℤ} {a b : ℕ} (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    (f * g).totalDegree ≤ a + b :=
  (totalDegree_mul f g).trans (add_le_add hf hg)

theorem total_degree_pow_le_of_le2 {f : MvPolynomial σ ℤ} {a : ℕ} (hf : f.totalDegree ≤ a) (n : ℕ) :
    (f ^ n).totalDegree ≤ n * a :=
  (totalDegree_pow f n).trans (Nat.mul_le_mul_left n hf)

theorem three_pow_le_two_pow_of_two_mul_le {n k : ℕ} (h : 2 * n ≤ k) : (3 : ℤ) ^ n ≤ 2 ^ k := by
  have h1 : (3 : ℤ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2 : (4 : ℤ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h3 : (2 : ℤ) ^ (2 * n) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  linarith

theorem three_pow_add_one_le_two_pow {n k : ℕ} (h : 2 * n + 2 ≤ k) : (3 : ℤ) ^ n + 1 ≤ 2 ^ k := by
  have h1 := three_pow_le_two_pow_of_two_mul_le (n := n + 1) (k := k) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have h3 : (1 : ℤ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  linarith

end AuxiliaryConstruction

section Construction3
variable {r : ℕ}

theorem variable_form_bounds (l : Constraint r) : (X l : MvPolynomial (Constraint r) ℤ).totalDegree ≤ 1 ∧
    coeffL1Norm4 (X l : MvPolynomial (Constraint r) ℤ) ≤ 1 ∧
    (X l : MvPolynomial (Constraint r) ℤ).IsWeightedHomogeneous (lossWeight r) (lossWeight r l) := by
  refine ⟨(totalDegree_X l).le, ?_, isWeightedHomogeneous_X (R := ℤ) (lossWeight r) l⟩
  have h := coeff_l1_norm_monomial_le2 (Finsupp.single l 1) (1 : ℤ)
  rw [abs_one] at h
  exact h

private theorem forall_fin_three_of_entries {α : Type} (Q : α → Prop) {a b c : α} (ha : Q a) (hb : Q b) (hc : Q c) (j : Fin 3) :
    Q (![a, b, c] j) := by
  fin_cases j
  exacts [ha, hb, hc]

theorem first_form_bounds (f : RelationIndex3 r) : f.selectedLinearForm.totalDegree ≤ 1 ∧ coeffL1Norm4 f.selectedLinearForm ≤ 2 ∧
    f.selectedLinearForm.IsWeightedHomogeneous (lossWeight r) 1 := by
  obtain ⟨a1, a2, a3⟩ := variable_form_bounds (r := r) (.inl 0)
  obtain ⟨b1, b2, first_index_card_le_two_pow_T⟩ := variable_form_bounds (r := r) (.inl 1)
  have hFirstAux7 : (X (.inl 0) : MvPolynomial (Constraint r) ℤ).IsWeightedHomogeneous (lossWeight r) 1 := a3
  have hSecondAux6 : (X (.inl 1) : MvPolynomial (Constraint r) ℤ).IsWeightedHomogeneous (lossWeight r) 1 := first_index_card_le_two_pow_T
  exact forall_fin_three_of_entries (fun g => g.totalDegree ≤ 1 ∧ coeffL1Norm4 g ≤ 2 ∧ g.IsWeightedHomogeneous (lossWeight r) 1)
    ⟨a1, by linarith, hFirstAux7⟩ ⟨b1, by linarith, hSecondAux6⟩
    ⟨(totalDegree_add _ _).trans (max_le a1 b1), (coeff_l1_norm_add_le6 _ _).trans (by linarith),
        hFirstAux7.add hSecondAux6⟩ f.eventual_base_mem

theorem second_form_bounds (f : RelationIndex3 r) : f.snd.totalDegree ≤ 1 ∧ coeffL1Norm4 f.snd ≤ 1 ∧
    f.snd.IsWeightedHomogeneous (lossWeight r) 1 := by
  obtain ⟨a1, a2, a3⟩ := variable_form_bounds (r := r) (.inl 0)
  obtain ⟨b1, b2, first_index_card_le_two_pow_T⟩ := variable_form_bounds (r := r) (.inl 1)
  have hFirstAux7 : (X (.inl 0) : MvPolynomial (Constraint r) ℤ).IsWeightedHomogeneous (lossWeight r) 1 := a3
  have hSecondAux6 : (X (.inl 1) : MvPolynomial (Constraint r) ℤ).IsWeightedHomogeneous (lossWeight r) 1 := first_index_card_le_two_pow_T
  exact forall_fin_three_of_entries (fun g => g.totalDegree ≤ 1 ∧ coeffL1Norm4 g ≤ 1 ∧ g.IsWeightedHomogeneous (lossWeight r) 1)
    ⟨b1, b2, hSecondAux6⟩ ⟨a1, a2, hFirstAux7⟩ ⟨a1, a2, hFirstAux7⟩ f.eventual_base_mem

theorem auxiliary_variable_bounds (f : RelationIndex3 r) (i : Fin 5) : (f.constraintVariable i).totalDegree ≤ 1 ∧
    coeffL1Norm4 (f.constraintVariable i) ≤ 1 ∧
    (f.constraintVariable i).IsWeightedHomogeneous (lossWeight r) (f.lossWeight i) :=
  variable_form_bounds (.inr (f, i))

theorem auxiliary_weight_three_eq_seven (f : RelationIndex3 r) : f.lossWeight 3 = 7 := by
  cases f <;> rfl

theorem auxiliary_weight_four_eq_seven (f : RelationIndex3 r) : f.lossWeight 4 = 7 := by
  cases f <;> rfl

theorem shift_factor_bounds (f : RelationIndex3 r) : f.scaleParameter.totalDegree ≤ 1 ∧ coeffL1Norm4 f.scaleParameter ≤ 1 ∧
    f.scaleParameter.IsWeightedHomogeneous (lossWeight r) (if f.shift then 7 else 0) := by
  unfold RelationIndex3.scaleParameter
  split_ifs
  · have h := auxiliary_variable_bounds f 3
    rw [auxiliary_weight_three_eq_seven] at h
    exact h
  · exact ⟨by simp, coeff_l1_norm_one_le, isWeightedHomogeneous_one ℤ _⟩

theorem top_form_bounds (f : RelationIndex3 r) : f.top.totalDegree ≤ 2 ∧ coeffL1Norm4 f.top ≤ 3 ∧
    f.top.IsWeightedHomogeneous (lossWeight r) (if f.shift then 8 else 1) := by
  obtain ⟨a1, a2, a3⟩ := first_form_bounds f
  obtain ⟨b1, b2, first_index_card_le_two_pow_T⟩ := second_form_bounds f
  unfold RelationIndex3.top
  split_ifs
  · obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results⟩ := auxiliary_variable_bounds f 3
    obtain ⟨d1, d2, d3⟩ := auxiliary_variable_bounds f 4
    rw [auxiliary_weight_three_eq_seven] at finiteness_branch_of_auxiliary_results
    rw [auxiliary_weight_four_eq_seven] at d3
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_, (finiteness_branch_of_auxiliary_results.mul a3).sub
        (d3.mul first_index_card_le_two_pow_T)⟩
    · exact total_degree_mul_le_of_le2 c1 a1
    · exact total_degree_mul_le_of_le2 d1 b1
    · have h1 := coeff_norm_mul_le_of_le3 c2 a2
      have h2 := coeff_norm_mul_le_of_le3 d2 b2
      exact (coeff_l1_norm_sub_le2 _ _).trans (by linarith)
  · exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3⟩

theorem six_form_bounds (f : RelationIndex3 r) (s : Fin 6) : (f.tripleForm s).totalDegree ≤ 2 ∧ coeffL1Norm4 (f.tripleForm s) ≤ 3 ∧
    (f.tripleForm s).IsWeightedHomogeneous (lossWeight r) (f.formWeight s) := by
  have theta_transport_of_fixes_level_eight : ∀ {g : MvPolynomial (Constraint r) ℤ} {m a : ℕ} {b : ℤ}, a ≤ 2 → b ≤ 3 →
      g.totalDegree ≤ a ∧ coeffL1Norm4 g ≤ b ∧ g.IsWeightedHomogeneous (lossWeight r) m →
      g.totalDegree ≤ 2 ∧ coeffL1Norm4 g ≤ 3 ∧ g.IsWeightedHomogeneous (lossWeight r) m :=
    fun ha hb h => ⟨h.1.trans ha, h.2.1.trans hb, h.2.2⟩
  fin_cases s
  exacts [theta_transport_of_fixes_level_eight (by norm_num) (by norm_num) (first_form_bounds f),
      theta_transport_of_fixes_level_eight (by norm_num) (by norm_num) (second_form_bounds f),
    theta_transport_of_fixes_level_eight (by norm_num) (by norm_num) (top_form_bounds f),
        theta_transport_of_fixes_level_eight (by norm_num) (by norm_num) (auxiliary_variable_bounds f 0),
    theta_transport_of_fixes_level_eight (by norm_num) (by norm_num) (auxiliary_variable_bounds f 1),
        theta_transport_of_fixes_level_eight (by norm_num) (by norm_num) (auxiliary_variable_bounds f 2)]

theorem exponent_pos_and_le_cube (f : RelationIndex3 r) : 1 ≤ f.e ∧ f.e ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, e', _⟩ | _
  · have := e'.isLt
    show 1 ≤ (e' : ℕ) + 1 ∧ (e' : ℕ) + 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show 1 ≤ 1 ∧ 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem k_le_cube (f : RelationIndex3 r) : f.k ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, _, k'⟩ | _
  · have := k'.isLt
    show (k' : ℕ) ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show r ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem auxiliary_weight_pos_and_le (f : RelationIndex3 r) (i : Fin 5) : 0 < f.lossWeight i ∧ f.lossWeight i ≤ 41 * (r + 1) ^ 3 := by
  have he := exponent_pos_and_le_cube f
  have hk := k_le_cube f
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with x | x <;> fin_cases i <;> simp [RelationIndex3.lossWeight] at he hk ⊢ <;> omega

theorem form_weight_le (f : RelationIndex3 r) (s : Fin 6) : f.formWeight s ≤ 41 * (r + 1) ^ 3 := by
  have h0 := auxiliary_weight_pos_and_le f 0
  have h1 := auxiliary_weight_pos_and_le f 1
  have h2 := auxiliary_weight_pos_and_le f 2
  have hM : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  fin_cases s <;> simp [RelationIndex3.formWeight] <;> (try split_ifs) <;> omega

theorem relation_weight_balance (f : RelationIndex3 r) :
    f.k * f.lossWeight 0 + f.e * (f.lossWeight 1 + ((if f.shift then 7 else 0) + 1)) =
      f.e * (f.lossWeight 2 + if f.shift then 8 else 1) := by
  rcases f with ⟨_, sh, _, _⟩ | _
  · cases sh <;> simp [RelationIndex3.lossWeight, RelationIndex3.e, RelationIndex3.k, RelationIndex3.shift] <;> ring
  · simp [RelationIndex3.lossWeight, RelationIndex3.e, RelationIndex3.k, RelationIndex3.shift]

theorem lead_is_weighted_homogeneous (f : RelationIndex3 r) : f.lead.IsWeightedHomogeneous (lossWeight r) f.leadWeight := by
  obtain ⟨_, _, hLeU⟩ := shift_factor_bounds f
  obtain ⟨_, _, sampleDegrees⟩ := auxiliary_variable_bounds f 2
  obtain ⟨_, _, hEstimate13⟩ := top_form_bounds f
  have h := ((hLeU.pow 2).mul (sampleDegrees.pow f.e)).mul (hEstimate13.pow (f.e - 1))
  have hfw : f.formWeight 2 = if f.shift then 8 else 1 := rfl
  have hw : 2 • (if f.shift then 7 else 0) + f.e • f.lossWeight 2 + (f.e - 1) • (if f.shift then 8 else 1) =
      f.leadWeight := by
    unfold RelationIndex3.leadWeight
    rw [hfw]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  rw [hw] at h
  exact h

end Construction3

end ConstraintPolynomialBounds

end ArithmeticCore.Flat.ExplicitAbc
