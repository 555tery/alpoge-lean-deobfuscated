/- Reading edition
Develops homogeneous polynomial evaluation on the projective line, characterizes vanishing
order by factorization and proves that coprime polynomial pairs have no common projective
zero.
-/

module

public import P.PrimeCoordinates.P.ProjectivePolynomialPairScores

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def tripleForm (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem triple_form_eq_fin_sum (D : ℕ) (q : k[X]) (x y : A) :
    tripleForm D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [tripleForm, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem linear_form_add (D : ℕ) (p q : k[X]) (x y : A) : tripleForm D (p + q) x y = tripleForm D p x y + tripleForm D q x y := by
  simp [tripleForm]

theorem triple_form_sub (D : ℕ) (p q : k[X]) (x y : A) : tripleForm D (p - q) x y = tripleForm D p x y - tripleForm D q x y := by
  simp [tripleForm]

theorem triple_form_const_mul (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    tripleForm D (C c * q) x y = algebraMap k A c * tripleForm D q x y := by
  simp [tripleForm]

theorem direct_sum_transpose_mul_form {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    tripleForm D (∑ i ∈ s, q i) x y = ∑ i ∈ s, tripleForm D (q i) x y := by
  simp [tripleForm, homogenize_finsetSum]

theorem triple_form_one (D : ℕ) (x y : A) : tripleForm D (1 : k[X]) x y = y ^ D := by
  simp [tripleForm]

theorem triple_form_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    tripleForm (D + E) (p * q) x y = tripleForm D p x y * tripleForm E q x y := by
  simp [tripleForm, homogenize_mul p q hp hq]

theorem nat_degree_linear_pow_le {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem triple_form_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    tripleForm n (L ^ n) x y = tripleForm 1 L x y ^ n := by
  induction n with
  | zero => simp [triple_form_one]
  | succ n ih => rw [pow_succ, triple_form_mul (nat_degree_linear_pow_le hL n) hL, ih, pow_succ]

theorem triple_form_linear (a b : k) (x y : A) :
    tripleForm 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [tripleForm]

theorem triple_form_scale (D : ℕ) (q : k[X]) (c x y : A) : tripleForm D q (c * x) (c * y) = c ^ D * tripleForm D q x y := by
  rw [triple_form_eq_fin_sum, triple_form_eq_fin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem triple_form_X_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : tripleForm D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem triple_form_eval_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : tripleForm D q v 1 = q.eval v := by
  rw [tripleForm, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem triple_form_one_zero (D : ℕ) (q : k[X]) : tripleForm D q (1 : k) 0 = q.coeff D := by
  rw [triple_form_eq_fin_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

theorem nat_degree_triple_form_linear_le (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (tripleForm D q L L').natDegree ≤ D := by
  rw [triple_form_eq_fin_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := nat_degree_linear_pow_le hL i
  have h₂ := nat_degree_linear_pow_le hL' (D - i)
  omega

theorem triple_form_comp_linear (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    tripleForm D (tripleForm D q L L') x y = tripleForm D q (tripleForm 1 L x y) (tripleForm 1 L' x y) := by
  rw [triple_form_eq_fin_sum D q L L', direct_sum_transpose_mul_form, triple_form_eq_fin_sum D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, triple_form_const_mul,
    triple_form_mul (nat_degree_linear_pow_le hL i) (nat_degree_linear_pow_le hL' j), triple_form_linear_pow hL,
        triple_form_linear_pow hL',
    mul_assoc]

def projectiveNumerator (s : OnePoint k) : k := s.elim 1 id
def projectiveDenominator (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := tripleForm D q (projectiveNumerator s) (projectiveDenominator s)
def ratio_scalar_descends (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem nat_degree_left_le_pair_degree (f g : k[X]) : f.natDegree ≤ pairDegree f g := le_max_left _ _

theorem nat_degree_right_le_pair_degree (f g : k[X]) : g.natDegree ≤ pairDegree f g := le_max_right _ _

theorem val_infty (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := triple_form_one_zero D q

theorem val_coe {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := triple_form_eval_one hq v

theorem natDegree_linear_le_one (s : OnePoint k) : (ratio_scalar_descends s).natDegree ≤ 1 := by
  cases s <;> simp [ratio_scalar_descends]

theorem point_polynomial_ne_zero (s : OnePoint k) : ratio_scalar_descends s ≠ 0 := by
  cases s <;> simp [ratio_scalar_descends, X_sub_C_ne_zero]

theorem val_point_linear_self (s : OnePoint k) : val 1 (ratio_scalar_descends s) s = 0 := by
  cases s with
  | infty => simp [val_infty, ratio_scalar_descends, coeff_one]
  | coe v => rw [val_coe (natDegree_linear_le_one _)]; simp [ratio_scalar_descends]

theorem eq_const_mul_point_linear_of_val_zero {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * ratio_scalar_descends s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, triple_form_linear, projectiveNumerator, projectiveDenominator, ratio_scalar_descends] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [val, triple_form_linear, projectiveNumerator, projectiveDenominator, OnePoint.elim_some, id,
          Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, ratio_scalar_descends, sub_eq_add_neg, mul_add]⟩

theorem coprime_point_linear_of_val_ne_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (ratio_scalar_descends s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [val_coe hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem target_polynomial_eq_triple_form (l : OnePoint k) (f g : k[X]) : targetPolynomial l f g =
    tripleForm 1 (ratio_scalar_descends l) g f := by
  cases l <;> simp [targetPolynomial, ratio_scalar_descends, tripleForm]

theorem projective_pair_eval_eq_ratio (f g : k[X]) (s : OnePoint k) :
    projectivePairEval f g s = ratio_const_of_sq_eq (val (pairDegree f g) f s) (val (pairDegree f g) g s) := by
  cases s with
  | infty => simp [projectivePairEval, val_infty]
  | coe v => rw [val_coe (nat_degree_left_le_pair_degree f g), val_coe (nat_degree_right_le_pair_degree f g)]; rfl

theorem le_vanishing_order_iff_factorization {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ projectiveVanishingOrder b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = ratio_scalar_descends b ^ m * r := by
  cases b with
  | infty =>
    simp only [projectiveVanishingOrder, ratio_scalar_descends, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [projectiveVanishingOrder, ratio_scalar_descends, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem vanishing_order_const_mul (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    projectiveVanishingOrder b D (C c * q) = projectiveVanishingOrder b D q := by
  cases b with
  | infty => simp [projectiveVanishingOrder, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [projectiveVanishingOrder, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

theorem val_ne_zero_or_of_coprime {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (pairDegree f g) f s ≠ 0 ∨ val (pairDegree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [val_infty, val_infty]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have hNeZeroOrNeZero := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [pairDegree]
    omega
  | coe v =>
    rw [val_coe (nat_degree_left_le_pair_degree f g), val_coe (nat_degree_right_le_pair_degree f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem pair_degree_eq_of_val_infty_ne_zero {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : pairDegree f g = D := by
  rw [val_infty, val_infty] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

theorem ratio_mul_left_cancel {c : k} (hc : c ≠ 0) (x y : k) : ratio_const_of_sq_eq (c * x) (c * y) = ratio_const_of_sq_eq x y := by
  by_cases hx : x = 0 <;> simp [ratio_const_of_sq_eq, hc, hx, mul_div_mul_left _ _ hc]

theorem exists_scale_projective_coordinates {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * projectiveNumerator (ratio_const_of_sq_eq x y) ∧ x = c * projectiveDenominator
        (ratio_const_of_sq_eq x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [ratio_const_of_sq_eq, hx,
      projectiveNumerator], by simp [ratio_const_of_sq_eq, hx, projectiveDenominator]⟩
  · exact ⟨x, hx, by simp [ratio_const_of_sq_eq, hx, projectiveNumerator, mul_div_cancel₀], by simp [ratio_const_of_sq_eq,
      hx, projectiveDenominator]⟩

end AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs
