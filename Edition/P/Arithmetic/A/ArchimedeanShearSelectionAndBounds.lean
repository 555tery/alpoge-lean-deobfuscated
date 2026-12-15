/- Reading edition
Counts roots and exceptional shifts at infinite places to select a bounded shear, then
controls its coefficients using the sum of coefficient houses.
-/

import P.Arithmetic.S.SquarefreeFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial NumberField Module

namespace BoundedGoodShearExists

variable {F : Type} [Field F]

private theorem infinite_place_add_le3 (w : InfinitePlace F) (a b : F) : w (a + b) ≤ w a + w b := by
  simpa only [InfinitePlace.coe_apply] using w.1.add_le a b

private theorem infinite_place_sub_le4 (w : InfinitePlace F) (a b : F) : w (a - b) ≤ w a + w b := by
  have h := w.1.add_le a (-b)
  rw [AbsoluteValue.map_neg] at h
  simpa only [InfinitePlace.coe_apply, sub_eq_add_neg] using h

private theorem infinite_place_nat_cast_mul (w : InfinitePlace F) (k : ℕ) (a : F) : w (k * a) = k * w a := by
  rw [map_mul, InfinitePlace.map_natCast]

private theorem place_add_nat_mul_le (w : InfinitePlace F) (j : ℕ) (x y : F) : w (x + j * y) ≤
    w x + j * w y :=
  (infinite_place_add_le3 w x _).trans_eq (by rw [infinite_place_nat_cast_mul])

def dehomogenizeAtSecondOne {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0)

theorem eval_dehomogenize_at_second_one {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (c : R) :
    (dehomogenizeAtSecondOne G).eval c = evalBinaryForm G c 1 := by
  simp [dehomogenizeAtSecondOne, evalBinaryForm, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two]

theorem binary_degree_eq_add (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem exponents_add_eq_of_coeff_ne_zero2 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    {m : Fin 2 →₀ ℕ} (hm : G.coeff m ≠ 0) : m 0 + m 1 = q := by
  rw [← binary_degree_eq_add]
  by_contra h
  exact hm (hG.coeff_eq_zero h)

theorem dehomogenize_second_nat_degree_le {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : (dehomogenizeAtSecondOne G).natDegree ≤ q := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have h := exponents_add_eq_of_coeff_ne_zero2 hG (MvPolynomial.mem_support_iff.mp hm)
  omega

theorem dehomogenize_second_coeff_eq_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (k : ℕ) :
    (dehomogenizeAtSecondOne G).coeff k = ∑ m ∈ G.support, if k = m 0 then G.coeff m else 0 := by
  simp [dehomogenizeAtSecondOne]

theorem dehomogenize_second_ne_zero {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0) : dehomogenizeAtSecondOne G ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  intro hP
  have hc := congrArg (fun P => Polynomial.coeff P (m₀ 0)) hP
  simp only [dehomogenize_second_coeff_eq_sum, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    exact hm₀ hc
  · intro m hm hNonzero
    rw [ite_eq_right_iff]
    intro heq
    have h1 := exponents_add_eq_of_coeff_ne_zero2 hG (MvPolynomial.mem_support_iff.mp hm)
    have h2 := exponents_add_eq_of_coeff_ne_zero2 hG hm₀
    refine absurd ?_ hNonzero
    ext i
    fin_cases i
    · exact heq.symm
    · simp only [Fin.mk_one]
      omega
  · intro hm
    exact absurd (MvPolynomial.mem_support_iff.mpr hm₀) hm

open Classical in
theorem card_neg_nat_roots_le_degree [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0)
    (s : Finset ℕ) : (s.filter fun j : ℕ => evalBinaryForm G (-(j : 𝓞 F)) 1 = 0).card ≤ q := by
  classical
  have hP := dehomogenize_second_ne_zero hG h0
  calc _ ≤ (dehomogenizeAtSecondOne G).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : 𝓞 F)) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          simp [Polynomial.mem_roots hP, eval_dehomogenize_at_second_one, hj.2]
        · intro a _ b _ hab
          simpa using hab
    _ ≤ (dehomogenizeAtSecondOne G).roots.card := Multiset.toFinset_card_le _
    _ ≤ (dehomogenizeAtSecondOne G).natDegree := Polynomial.card_roots' _
    _ ≤ q := dehomogenize_second_nat_degree_le hG

theorem card_infinite_places_le_finrank2 [NumberField F] : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos

theorem two_small_shifts_impossible (w : InfinitePlace F) (x y : F) {n j j' : ℕ} (hj' : j' < n + 1) (hlt : j < j')
    (h : 2 * (n + 1) * w (x + j * y) < max (w x) (w y))
    (h' : 2 * (n + 1) * w (x + j' * y) < max (w x) (w y)) : False := by
  have hy : w y ≤ w (x + j' * y) + w (x + j * y) := by
    have e : (((j' - j : ℕ) : F)) * y = (x + j' * y) - (x + j * y) := by
      push_cast [Nat.cast_sub hlt.le]
      ring
    have h1 := infinite_place_sub_le4 w (x + j' * y) (x + j * y)
    rw [← e, infinite_place_nat_cast_mul] at h1
    have h2 : (1 : ℝ) ≤ ((j' - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j' - j)
    nlinarith [apply_nonneg w y]
  have hx : w x ≤ w (x + j * y) + j * w y := by
    have h1 := infinite_place_sub_le4 w (x + j * y) (j * y)
    rwa [add_sub_cancel_right, infinite_place_nat_cast_mul] at h1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have hA := apply_nonneg w (x + j * y)
  have hB := apply_nonneg w (x + j' * y)
  have hM : max (w x) (w y) ≤ (n + 1) * (w (x + j * y) + w (x + j' * y)) := by
    refine max_le ?_ ?_
    · nlinarith [apply_nonneg w y]
    · nlinarith
  nlinarith

theorem card_small_shifts_le_one2 (w : InfinitePlace F) (x y : F) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w (x + j * y) < max (w x) (w y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with hab | hab
  · exact two_small_shifts_impossible w x y hb.1 hab ha.2 hb.2
  · exact two_small_shifts_impossible w x y ha.1 hab hb.2 ha.2

theorem log_lower_bound_of_mul_le {H M A c : ℝ} (hNonneg42 : 0 ≤ M) (hA : M = 0 → A = 0) (hLeMul4 : M ≤ c * A) (hc : 1 ≤ c)
    (hH : H ≤ Real.log M) : H - Real.log c ≤ Real.log A := by
  rcases eq_or_lt_of_le hNonneg42 with h0 | hpos
  · rw [hA h0.symm, Real.log_zero]
    rw [← h0, Real.log_zero] at hH
    linarith [Real.log_nonneg hc]
  · have hAPos : 0 < A := by
      by_contra hle
      nlinarith
    have := Real.log_le_log hpos hLeMul4
    rw [Real.log_mul (by positivity) hAPos.ne'] at this
    linarith

end BoundedGoodShearExists

open BoundedGoodShearExists in
theorem exists_bounded_good_shear : BoundedGoodShearExists := by
  intro F _ _ q G hqCond hG x y H hH
  classical
  let n := finrank ℚ F + q
  let small : InfinitePlace F → Finset ℕ := fun w =>
    (Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F))
  let zeros : Finset ℕ := (Finset.range (n + 1)).filter fun j : ℕ => evalBinaryForm G (-(j : 𝓞 F)) 1 = 0
  have hcard : (zeros ∪ Finset.univ.biUnion small).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    have h1 : (Finset.univ.biUnion small).card ≤ finrank ℚ F :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun w _ => card_small_shifts_le_one2 w _ _ n).trans
        (by simpa using card_infinite_places_le_finrank2 (F := F)))
    have h2 : zeros.card ≤ q := card_neg_nat_roots_le_degree hG hqCond _
    have := Finset.card_union_le zeros (Finset.univ.biUnion small)
    omega
  obtain ⟨j, hj, hjNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists] at hjNotMem
  have hjn : j < n + 1 := Finset.mem_range.mp hj
  refine ⟨j, by omega, fun hz => hjNotMem.1 (Finset.mem_filter.mpr ⟨hj, hz⟩), fun w => ?_⟩
  have hw : ¬ 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F)) :=
    fun hlt => hjNotMem.2 w (Finset.mem_filter.mpr ⟨hj, hlt⟩)
  have hcast : ((n : ℕ) : ℝ) + 1 = (finrank ℚ F : ℝ) + q + 1 := by push_cast [n]; ring
  refine log_lower_bound_of_mul_le (le_max_of_le_left (apply_nonneg w _)) (fun h0 => ?_) ?_ ?_ (hH w)
  · have hx : w (x : F) = 0 := le_antisymm (h0 ▸ le_max_left _ _) (apply_nonneg w _)
    have hy : w (y : F) = 0 := le_antisymm (h0 ▸ le_max_right _ _) (apply_nonneg w _)
    have := place_add_nat_mul_le w j x y
    rw [hx, hy, mul_zero, add_zero] at this
    exact le_antisymm this (apply_nonneg w _)
  · rw [← hcast]
    exact not_lt.mp hw
  · rw [← hcast]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

end ArithmeticCore.SquarefreeHomogeneousForm

end

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial NumberField ArithmeticCore.HeightElimination

variable {F : Type} [Field F] [NumberField F]

private theorem house_coe_zero : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def coeffHouseSum3 (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem coeff_house_sum_nonneg3 (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ coeffHouseSum3 P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem coeff_house_sum_eq_sum_of_support_subset (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : coeffHouseSum3 P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact house_coe_zero

private theorem house_coeff_le_coeff_house_sum3 (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ coeffHouseSum3 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, house_coe_zero]
    exact coeff_house_sum_nonneg3 P

private theorem coeff_house_sum_add_le4 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    coeffHouseSum3 (P + Q) ≤ coeffHouseSum3 P + coeffHouseSum3 Q := by
  classical
  rw [coeff_house_sum_eq_sum_of_support_subset (P + Q) (support_add (p := P) (q := Q)),
    coeff_house_sum_eq_sum_of_support_subset P Finset.subset_union_left,
        coeff_house_sum_eq_sum_of_support_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem coeff_house_sum_sum_le2 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    coeffHouseSum3 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, coeffHouseSum3 (P i) :=
  Finset.le_sum_of_subadditive coeffHouseSum3 (by simp [coeffHouseSum3]) coeff_house_sum_add_le4 s P

private theorem bivariate_house_norm_monomial_le (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    coeffHouseSum3 (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [coeff_house_sum_eq_sum_of_support_subset _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem coeff_house_sum_mul_le4 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    coeffHouseSum3 (P * Q) ≤ coeffHouseSum3 P * coeffHouseSum3 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : coeffHouseSum3 P * coeffHouseSum3 Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold coeffHouseSum3
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (coeff_house_sum_sum_le2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (coeff_house_sum_sum_le2 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (bivariate_house_norm_monomial_le _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem coeff_house_sum_one_le3 : coeffHouseSum3 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (bivariate_house_norm_monomial_le 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem coeff_house_sum_pow_le4 (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    coeffHouseSum3 (P ^ n) ≤ coeffHouseSum3 P ^ n := by
  induction n with
  | zero => simpa using coeff_house_sum_one_le3
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_house_sum_mul_le4 _ _).trans
      (mul_le_mul_of_nonneg_right ih (coeff_house_sum_nonneg3 P))

private theorem house_integral_int_cast (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem bivariate_house_norm_X_one_le : coeffHouseSum3 (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (bivariate_house_norm_monomial_le _ 1).trans ?_
  have := house_integral_int_cast (F := F) 1
  push_cast at this
  simp [this]

private theorem house_norm_sheared_X_zero_le (j : ℕ) :
    coeffHouseSum3 (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1)
          ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (coeff_house_sum_add_le4 _ _).trans ?_
  refine (add_le_add (bivariate_house_norm_monomial_le _ _) (bivariate_house_norm_monomial_le _ _)).trans ?_
  rw [house_integral_int_cast, house_integral_int_cast]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem shear_eq_sum_support (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    shearMatrix j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [shearMatrix, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem exponent_sum_eq_degree_of_mem_support {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem card_support_le_degree_add_one2 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_)
            (fun d hd e he hde => ?_)
        · have := exponent_sum_eq_degree_of_mem_support hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := exponent_sum_eq_degree_of_mem_support hG hd
          have h2 := exponent_sum_eq_degree_of_mem_support hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem house_le_exp_of_log_house_le3 (c : 𝓞 F) {B : ℝ} (h : logHouse c ≤ B) : house ((c : 𝓞 F) : F) ≤
    Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (logHouse c) := by
    unfold logHouse
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (logHouse c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem bivariate_house_norm_shear_le {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, logHouse (G.coeff i) ≤ B) :
    coeffHouseSum3 (shearMatrix (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [shear_eq_sum_support]
  refine (coeff_house_sum_sum_le2 _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hHouseBound2 : ∀ d ∈ G.support, coeffHouseSum3
      (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := exponent_sum_eq_degree_of_mem_support hG hd; omega
    calc _ ≤ coeffHouseSum3 (C (G.coeff d)) * coeffHouseSum3 ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          coeff_house_sum_mul_le4 _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (coeff_house_sum_nonneg3 _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (bivariate_house_norm_monomial_le 0 _).trans (house_le_exp_of_log_house_le3 _ (hc d))
          · refine (coeff_house_sum_mul_le4 _ _).trans
                (mul_le_mul ?_ ?_ (coeff_house_sum_nonneg3 _) (by positivity))
            · exact (coeff_house_sum_pow_le4 _ _).trans
                  (pow_le_pow_left₀ (coeff_house_sum_nonneg3 _) (house_norm_sheared_X_zero_le j) _)
            · exact (coeff_house_sum_pow_le4 _ _).trans (pow_le_one₀ (coeff_house_sum_nonneg3 _) bivariate_house_norm_X_one_le)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, coeffHouseSum3 (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum hHouseBound2
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_support_le_degree_add_one2 hG) (by positivity)

theorem shear_coeff_log_house_bound : ShearCoeffLogHouseBound := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hOneLe : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB)
        (one_le_pow₀ hj))
  have hHouseBound : house ((((shearMatrix (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤
      (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (house_coeff_le_coeff_house_sum3 _ _).trans (bivariate_house_norm_shear_le j hG hc)
  have hHeightLog : logHouse ((shearMatrix (j : 𝓞 F) G).coeff i) ≤
      Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold logHouse
    exact Real.log_le_log (by positivity) (max_le hOneLe hHouseBound)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end ArithmeticCore.SquarefreeHomogeneousForm

end
