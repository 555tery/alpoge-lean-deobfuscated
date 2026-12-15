/- Reading edition
Defines the sum of coefficient houses for multivariate polynomials over algebraic integers
and proves bounds for arithmetic operations, determinants, and logarithmic heights.
-/

import P.ExplicitBounds.A.ArithmeticSolutionComponentBounds
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2.WeightBudget
open ArithmeticCore
open _root_.NumberField ArithmeticCore MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem house_nonneg2 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem house_zero3 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem house_one_le_one : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem house_add_le2 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y :
    F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem house_mul_le3 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y :
    F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_neg2 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

theorem house_int_cast_le_abs (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]

theorem house_nat_cast_le (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := house_int_cast_le_abs (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h

section Poly
variable {σ : Type}

def coeffHouseSum (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem coeffHouseSum_nonneg (p : MvPolynomial σ (𝓞 F)) : 0 ≤ coeffHouseSum p :=
  Finset.sum_nonneg fun _ _ => house_nonneg2 _

theorem coeffHouseSum_eq_sum_of_support_subset (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆
    s) :
    coeffHouseSum p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold coeffHouseSum
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, house_zero3]

theorem house_coeff_le_coeffHouseSum (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ coeffHouseSum p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg2 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, house_zero3]
    exact coeffHouseSum_nonneg p

theorem coeffHouseSum_zero : coeffHouseSum (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [coeffHouseSum]

theorem coeffHouseSum_monomial (m : σ →₀ ℕ) (c : 𝓞 F) : coeffHouseSum (MvPolynomial.monomial m
    c) = house (c : F) := by
  classical
  rw [coeffHouseSum_eq_sum_of_support_subset _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem coeffHouseSum_C (c : 𝓞 F) : coeffHouseSum (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, coeffHouseSum_monomial]

theorem coeffHouseSum_one_le : coeffHouseSum (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, coeffHouseSum_C]
  exact house_one_le_one

theorem coeffHouseSum_X_le (v : σ) : coeffHouseSum (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, coeffHouseSum_monomial]
  exact house_one_le_one

theorem coeffHouseSum_add_le (p q : MvPolynomial σ (𝓞 F)) : coeffHouseSum (p +
    q) ≤ coeffHouseSum p + coeffHouseSum q := by
  classical
  rw [coeffHouseSum_eq_sum_of_support_subset (p + q) MvPolynomial.support_add,
    coeffHouseSum_eq_sum_of_support_subset p Finset.subset_union_left, coeffHouseSum_eq_sum_of_support_subset q
        Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact house_add_le2 _ _

theorem coeffHouseSum_neg (p : MvPolynomial σ (𝓞 F)) : coeffHouseSum (-p) = coeffHouseSum p := by
  unfold coeffHouseSum
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, house_neg2]

theorem coeffHouseSum_sub_le (p q : MvPolynomial σ (𝓞 F)) : coeffHouseSum (p -
    q) ≤ coeffHouseSum p + coeffHouseSum q := by
  rw [sub_eq_add_neg, ← coeffHouseSum_neg q]
  exact coeffHouseSum_add_le _ _

theorem coeffHouseSum_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    coeffHouseSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffHouseSum (f i) :=
  Finset.le_sum_of_subadditive coeffHouseSum coeffHouseSum_zero.le coeffHouseSum_add_le s f

theorem coeffHouseSum_mul_le (p q : MvPolynomial σ (𝓞 F)) : coeffHouseSum (p *
    q) ≤ coeffHouseSum p * coeffHouseSum q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc coeffHouseSum (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
         q.coeff b))
      ≤ ∑ a ∈ p.support, coeffHouseSum (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
          q.coeff b)) :=
        coeffHouseSum_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F)
        : F) := by
        refine Finset.sum_le_sum fun a _ => (coeffHouseSum_sum_le _ _).trans (Finset.sum_le_sum fun
            b _ => ?_)
        rw [coeffHouseSum_monomial]
        exact house_mul_le3 _ _
    _ = coeffHouseSum p * coeffHouseSum q := by
        unfold coeffHouseSum
        rw [Finset.sum_mul_sum]

theorem coeffHouseSum_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    coeffHouseSum (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffHouseSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffHouseSum_one_le
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coeffHouseSum_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (coeffHouseSum_nonneg _))

theorem coeffHouseSum_pow_le (p : MvPolynomial σ (𝓞 F)) (n : ℕ) : coeffHouseSum (p ^
    n) ≤ coeffHouseSum p ^ n := by
  induction n with
  | zero => simpa using coeffHouseSum_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeffHouseSum_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (coeffHouseSum_nonneg _))

theorem coeffHouseSum_intUnit_smul_le (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) : coeffHouseSum (u •
    p) ≤ coeffHouseSum p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, coeffHouseSum_neg])

theorem coeffHouseSum_det_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, coeffHouseSum (M i j) ≤ B) :
    coeffHouseSum M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc coeffHouseSum (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, coeffHouseSum (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := coeffHouseSum_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (coeffHouseSum_intUnit_smul_le _ _).trans ?_
        refine (coeffHouseSum_prod_le _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => coeffHouseSum_nonneg _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Poly

theorem house_det_le_factorial_mul_pow3 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := coeffHouseSum_det_le (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞
      F)).mapMatrix A)
    (B := B) (fun i j => by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, coeffHouseSum_C]; exact hB i j)
  rwa [← RingHom.map_det, coeffHouseSum_C] at h

theorem log_house_nonneg2 (x : 𝓞 F) : 0 ≤ HeightElimination.logHouse x := Real.log_nonneg (le_max_left _ _)

theorem max_one_house_eq_exp_logHouse (x : 𝓞 F) : max 1 (house (x : F)) = Real.exp (HeightElimination.logHouse x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem house_le_exp_log_house (x : 𝓞 F) : house (x : F) ≤ Real.exp (HeightElimination.logHouse x) :=
  (max_one_house_eq_exp_logHouse x) ▸ le_max_right _ _

theorem log_house_le_of_house_le_exp (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp
    L) : HeightElimination.logHouse x ≤ L := by
  unfold HeightElimination.logHouse
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)

theorem log_house_zero : HeightElimination.logHouse (0 : 𝓞 F) = 0 := by
  unfold HeightElimination.logHouse
  rw [house_zero3, max_eq_left zero_le_one, Real.log_one]

theorem log_house_mul_le (x y : 𝓞 F) : HeightElimination.logHouse (x * y) ≤ HeightElimination.logHouse x +
    HeightElimination.logHouse y := by
  refine log_house_le_of_house_le_exp _ (add_nonneg (log_house_nonneg2 x) (log_house_nonneg2 y)) ?_
  rw [Real.exp_add]
  exact (house_mul_le3 x y).trans (mul_le_mul (house_le_exp_log_house x) (house_le_exp_log_house y)
    (house_nonneg2 y) (Real.exp_pos _).le)

theorem log_house_pow_le (x : 𝓞 F) (n : ℕ) : HeightElimination.logHouse (x ^ n) ≤ n * HeightElimination.logHouse x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact log_house_le_of_house_le_exp _ le_rfl (by rw [Real.exp_zero]; exact house_one_le_one)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (log_house_mul_le _ _).trans (by linarith)

theorem log_house_prod_le_sum {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : HeightElimination.logHouse (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, HeightElimination.logHouse (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact log_house_le_of_house_le_exp _ le_rfl (by rw [Real.exp_zero]; exact house_one_le_one)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_house_mul_le _ _).trans (by linarith)

theorem integer_log_height_nonneg2 (M : ℤ) : 0 ≤ ArithmeticCore.integerLogHeight M := Real.log_nonneg (le_max_left _ _)

theorem max_one_abs_eq_exp_integerLogHeight (M : ℤ) : max 1 |(M : ℝ)| = Real.exp (ArithmeticCore.integerLogHeight M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem log_abs_le_integer_log_height (M : ℤ) : Real.log |(M : ℝ)| ≤ ArithmeticCore.integerLogHeight M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using integer_log_height_nonneg2 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)

theorem integer_log_height_mul_le2 (M M' : ℤ) : ArithmeticCore.integerLogHeight (M * M') ≤
    ArithmeticCore.integerLogHeight M + ArithmeticCore.integerLogHeight M' := by
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem integer_log_height_prod_le_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) : ArithmeticCore.integerLogHeight (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, ArithmeticCore.integerLogHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ArithmeticCore.integerLogHeight]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (integer_log_height_mul_le2 _ _).trans (by linarith)

theorem house_intCast_le_exp_integerLogHeight (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ Real.exp (ArithmeticCore.integerLogHeight M) :=
  (house_int_cast_le_abs M).trans ((le_max_right _ _).trans (max_one_abs_eq_exp_integerLogHeight M).le)

end ArithBounds.SubspaceTheorem2.WeightBudget
