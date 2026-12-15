/- Reading edition
Encodes cubic presentations by integral polynomial equations, bounds their coefficients
after clearing denominators, and applies a small solution estimate to obtain controlled
number field presentations.
-/

module
public import P.Consequences.P.PositiveGenusPointCountingFramework
public import P.Consequences.B.BoundedDescentForSplitCubicData

public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting.QuotientClosure
open NumberField Height Real Module Polynomial ArithmeticCore.V.Vojta ArithmeticResults.IntegralPointCounting.SplitCubicDescent

namespace NumberFieldDescendable

variable {d n : ℕ}

def clearedPower (n : ℕ) (q : ℚ) (i : ℕ) : ℤ := q.num ^ i * (q.den : ℤ) ^ (n - i)

def clearedNumeratorForm (c : Fin d × Fin (n + 1) → ParamVars2 d n) (z : ℚ × ℚ) : MvPolynomial (ParamVars2 d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (clearedPower n z.2 p.1 * clearedPower n z.1 p.2) * MvPolynomial.X (c p)

def clearedDenominatorForm (z : ℚ × ℚ) : MvPolynomial (ParamVars2 d n) ℤ :=
  ∑ q : Fin (n + 1), MvPolynomial.C ((z.2.den : ℤ) ^ n * clearedPower n z.1 q) *
    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl q)))

def rootVariable (a : Fin 3) : MvPolynomial (ParamVars2 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def cubicRelationPoly (z : ℚ × ℚ) : MvPolynomial (ParamVars2 d n) ℤ :=
  clearedNumeratorForm (fun p => Sum.inr (Sum.inl p)) z ^ 2 * clearedDenominatorForm z -
    ∏ a : Fin 3, (clearedNumeratorForm Sum.inl z - rootVariable a * clearedDenominatorForm z)

def cubicPresentationSystem (T : Finset (ℚ × ℚ)) (E : Finset ℚ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (ParamVars2 d n) ℤ) :=
  {f | (∃ z ∈ T, z.1 ∉ E ∧ f = cubicRelationPoly z) ∨ f = inverse i j l}

theorem cast_clearedPower {k : Type} [Field k] [CharZero k] (q : ℚ) {i : ℕ} (hi : i ≤ n) :
    (clearedPower n q i : k) = (q : k) ^ i * (q.den : k) ^ n := by
  have hden : (q.den : k) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hnum : (q.num : k) = (q : k) * q.den := by
    rw [Rat.cast_def]
    field_simp
  rw [clearedPower]
  push_cast
  rw [hnum, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]

theorem den_pow_mul_den_pow_ne_zero {k : Type} [Field k] [CharZero k] (z : ℚ × ℚ) : (z.2.den : k) ^ n * (z.1.den : k) ^ n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 z.2.den_ne_zero)) (pow_ne_zero _ (Nat.cast_ne_zero.2 z.1.den_ne_zero))

theorem aeval_clearedNumeratorForm {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : ParamVars2 d n → k)
    (c : Fin d × Fin (n + 1) → ParamVars2 d n) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (clearedNumeratorForm c z) =
      (z.2.den : k) ^ n * (z.1.den : k) ^ n * (polyOfCoeffs4 fun p => u (c p)).evalEval (z.1 : k) (z.2 : k) := by
  rw [eval_eval_bivariate_of_coeffs, Finset.mul_sum]
  simp only [clearedNumeratorForm, map_sum, map_mul, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cast_clearedPower _ (by have := p.1.2; omega), cast_clearedPower _ (by have := p.2.2; omega)]
  ring

theorem aeval_clearedDenominatorForm {k : Type} [Field k] [CharZero k] (u : ParamVars2 d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (clearedDenominatorForm (d := d) z) = (z.2.den : k) ^ n * (z.1.den : k) ^ n *
      (univariateOfCoeffs fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) := by
  rw [eval_univariate_of_coeffs, Finset.mul_sum]
  simp only [clearedDenominatorForm, map_sum, map_mul, map_pow, map_natCast, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cast_clearedPower _ (by have := q.2; omega)]
  ring

theorem aeval_cleared_cubic_relation {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : ParamVars2 d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (cubicRelationPoly z) = ((z.2.den : k) ^ n * (z.1.den : k) ^ n) ^ 3 *
      ((polyOfCoeffs4 fun p => u (Sum.inr (Sum.inl p))).evalEval (z.1 : k) (z.2 : k) ^ 2 *
          (univariateOfCoeffs fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) -
        ∏ a : Fin 3, ((polyOfCoeffs4 fun p => u (Sum.inl p)).evalEval (z.1 : k) (z.2 : k) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            (univariateOfCoeffs fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k))) := by
  simp only [cubicRelationPoly, map_sub, map_mul, map_pow, map_prod, aeval_clearedNumeratorForm hdn,
      aeval_clearedDenominatorForm, rootVariable,
    MvPolynomial.aeval_X]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  ring

theorem clear_cubic_denominator {k : Type} [Field k] {x y y' : k} (hx : x ≠ 0) (e : Fin 3 → k) :
    y' ^ 2 * x - ∏ a : Fin 3, (y - e a * x) = x ^ 3 * ((y' / x) ^ 2 - ∏ a : Fin 3, (y / x - e a)) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  field_simp

theorem split_cubic_data_of_common_zero {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (ℚ × ℚ)} {E : Finset ℚ}
    {i : Fin d} {j l : Fin (n + 1)} (hdn : d ≤ n) (hE : E.card ≤ n) (u : ParamVars2 d n → k)
    (hu : IsCommonZero (cubicPresentationSystem T E i j l) u) (hSZero : S 0) (hS : ∀ s, S (u s)) : SplitCubicData S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [aeval_inverse_constraint] at hinv
  have hProdBound : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at hProdBound
  obtain ⟨⟨hbl, hm⟩, ⟨hPair2, hNondeg9⟩, h12⟩ := hProdBound
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : univariateOfCoeffs b ≠ 0 := fun h => hbl (by rw [← univariate_coeff_at_index b l, h, coeff_zero])
  have hRatioBound : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → FractionBounds S d (2 * n) (polyOfCoeffs4 c)
      (univariateOfCoeffs b) :=
    fun c hc => ⟨nat_degree_bivariate_lt hd c, fun i => (nat_degree_bivariate_coeff_le c i).trans (by omega), hB,
      (nat_degree_univariate_le b).trans (by omega),
      fun i j => (bivariate_coeff_zero_or_entry c i j).elim (fun h => h ▸ hSZero) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (univariate_coeff_zero_or_entry b j).elim (fun h => h ▸ hSZero) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℚ := (T.image fun z => z.1).filter fun x => (univariateOfCoeffs b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (univariateOfCoeffs b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℚ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Rat.cast_injective h
      _ ≤ (univariateOfCoeffs b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (univariateOfCoeffs b).natDegree := card_roots' _
      _ ≤ n := nat_degree_univariate_le b
  refine ⟨polyOfCoeffs4 a, polyOfCoeffs4 a', univariateOfCoeffs b, e, E ∪ R, hRatioBound a fun p => hS _,
      hRatioBound a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [bivariate_coeff_at_index a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, univariate_coeff_at_index]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy hPair2
      | exact absurd hxy.symm hPair2
      | exact absurd hxy hNondeg9
      | exact absurd hxy.symm hNondeg9
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz hNormLe6
    simp only [Finset.mem_union, not_or] at hNormLe6
    have hB0 : (univariateOfCoeffs b).eval (z.1 : k) ≠ 0 := fun h =>
      hNormLe6.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, hNormLe6.1, rfl⟩)
    rw [aeval_cleared_cubic_relation hdn, clear_cubic_denominator hB0] at hr
    have hr' := (mul_eq_zero.1 ((mul_eq_zero.1 hr).resolve_left (pow_ne_zero _ (den_pow_mul_den_pow_ne_zero z)))).resolve_left
      (pow_ne_zero _ hB0)
    exact sub_eq_zero.1 hr'

theorem exists_common_zero_of_split_cubic_data {k : Type} [Field k] [CharZero k] {S : k → Prop} {T : Finset (ℚ × ℚ)} (hdn : d ≤ n)
    (h : SplitCubicData S d n T) : ∃ E : Finset ℚ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : ParamVars2 d n → k),
      IsCommonZero (cubicPresentationSystem T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  set l : Fin (n + 1) := ⟨B.natDegree, Nat.lt_succ_of_le hA.2.2.2.1⟩
  have hl : B.coeff l ≠ 0 := leadingCoeff_ne_zero.2 hA.2.2.1
  set m : Fin d → Fin (n + 1) → k := fun i j =>
    (A.coeff i).coeff j * B.coeff l - if (i : ℕ) = 0 then (A.coeff i).coeff l * B.coeff j else 0
  have hm : ∃ i j, m i j ≠ 0 := by
    by_contra hm
    simp only [not_exists, ne_eq, not_not] at hm
    apply hc ((A.coeff 0).coeff l / B.coeff l)
    ext i j
    rw [coeff_C]
    have hA1 := hA.1
    have hB1 := hA.2.2.2.1
    by_cases hij : i < d ∧ j < n + 1
    · have := hm ⟨i, hij.1⟩ ⟨j, hij.2⟩
      simp only [m] at this
      split_ifs at this ⊢ with hi
      · subst hi
        rw [coeff_C_mul]
        field_simp
        linear_combination this
      · rw [coeff_zero]
        rw [sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hl
    · rw [not_and_or, not_lt, not_lt] at hij
      have hz : (A.coeff i).coeff j = 0 := by
        by_cases hi : i < d
        · exact coeff_eq_zero_of_natDegree_lt (by have := hA.2.1 i; omega)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]
      rw [hz]
      split_ifs with hi
      · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (by omega), mul_zero]
      · rw [coeff_zero]
  obtain ⟨i, j, hij⟩ := hm
  have hΔ : (e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    exact ⟨⟨fun h => by simpa using he h, fun h => by simpa using he h⟩, fun h => by simpa using he h⟩
  refine ⟨E, hE, i, j, l, Sum.elim (fun p => (A.coeff p.1).coeff p.2) (Sum.elim (fun p => (A'.coeff p.1).coeff p.2)
    (Sum.elim (fun q => B.coeff q) (Sum.elim e fun _ => (B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) *
      (e 1 - e 2)))⁻¹))), ?_⟩
  rintro f (⟨z, hz, hNormLe6, rfl⟩ | rfl)
  · rw [aeval_cleared_cubic_relation hdn]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [bivariate_of_coeffs_eq_self hA.1 hA.2.1, bivariate_of_coeffs_eq_self hA'.1 hA'.2.1, univariate_of_coeffs_eq_self hA.2.2.2.1]
    obtain ⟨hB0, hWitness⟩ := hT z hz hNormLe6
    rw [clear_cubic_denominator hB0, hWitness, sub_self, mul_zero, mul_zero]
  · rw [aeval_inverse_constraint]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hNonzero : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at hNonzero
    rw [inv_mul_cancel₀ hNonzero, sub_self]

theorem abs_num_le_and_den_le_of_logHeight_le {q : ℚ} {J : ℝ} (h : logHeight₁ q ≤ J) : |(q.num : ℝ)| ≤ exp J ∧ (q.den : ℝ) ≤ exp J := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) := by exact_mod_cast lt_max_of_lt_right q.den_pos
  have hle := (Real.log_le_iff_le_exp hpos).1 h
  refine ⟨?_, (by exact_mod_cast le_max_right q.num.natAbs q.den : (q.den : ℝ) ≤ _).trans hle⟩
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact (by exact_mod_cast le_max_left q.num.natAbs q.den : (q.num.natAbs : ℝ) ≤ _).trans hle

theorem abs_clearedPower_le {q : ℚ} {K : ℝ} (hnum : |(q.num : ℝ)| ≤ K) (hden : (q.den : ℝ) ≤ K) {i : ℕ}
    (hi : i ≤ n) : |((clearedPower n q i : ℤ) : ℝ)| ≤ K ^ n := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hnum
  rw [clearedPower]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  calc |(q.num : ℝ)| ^ i * (q.den : ℝ) ^ (n - i) ≤ K ^ i * K ^ (n - i) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hnum i) (pow_le_pow_left₀ (by positivity) hden _)
          (by positivity) (by positivity)
    _ = K ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi]

theorem small_clearedNumeratorForm (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) (c : Fin d × Fin (n + 1) → ParamVars2 d n) :
    Small2 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (clearedNumeratorForm c z) := by
  refine (small_linear_combination (M := K ^ (2 * n)) Finset.univ
    (fun p : Fin d × Fin (n + 1) => clearedPower n z.2 p.1 * clearedPower n z.1 p.2) c fun p _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, two_mul, pow_add]
    exact mul_le_mul (abs_clearedPower_le hy.1 hy.2 (by have := p.1.2; omega))
      (abs_clearedPower_le hx.1 hx.2 (by have := p.2.2; omega)) (abs_nonneg _)
      (pow_nonneg ((abs_nonneg _).trans hx.1) _)
  · have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      have : (d : ℝ) ≤ n := by exact_mod_cast hdn
      nlinarith
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg ((abs_nonneg _).trans hx.1) _)

theorem small_clearedDenominatorForm {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K) (hy : (z.2.den : ℝ) ≤ K) :
    Small2 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (clearedDenominatorForm (d := d) (n := n) z) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hx.1
  refine (small_linear_combination (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => (z.2.den : ℤ) ^ n * clearedPower n z.1 q)
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : ParamVars2 d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, abs_pow, Nat.abs_cast, two_mul, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hy n) (abs_clearedPower_le hx.1 hx.2 (by have := q.2; omega))
      (abs_nonneg _) (pow_nonneg hK _)
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hK _)

theorem small_cleared_cubic_relation (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) :
    Small2 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (cubicRelationPoly (d := d) (n := n) z) := by
  have hA := small_clearedNumeratorForm hdn hx hy Sum.inl
  have hA' := small_clearedNumeratorForm hdn hx hy fun p => Sum.inr (Sum.inl p)
  have hB := small_clearedDenominatorForm (d := d) (n := n) hx hy.2
  have h2 : ∀ a : Fin 3, Small2 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (clearedNumeratorForm Sum.inl z - rootVariable a * clearedDenominatorForm z) :=
    fun a => (hA.mono (by norm_num) le_rfl).sub2 ((small_var _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [cubicRelationPoly, Fin.prod_univ_three, sq (clearedNumeratorForm (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).sub2 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

end NumberFieldDescendable

open NumberFieldDescendable SplitCubicDescent in
theorem scaled : ∀ (G G' : ℕ → ℕ), ArithmeticCore.V.Vojta.Lift G G' → ArithmeticResults.IntegralPointCounting.BoundedNumberFieldZero G →
    ArithmeticResults.IntegralPointCounting.QuotientClosure.NumberFieldDescendable G' := by
  intro G G' hG zero d n J T hdn hIndexJ hT hData4
  obtain ⟨E, hE, i, j, l, u₀, hAux4⟩ := exists_common_zero_of_split_cubic_data hdn hData4
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have hTransfer26 : ∀ f ∈ cubicPresentationSystem T E i j l, Sized2 (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((small_cleared_cubic_relation hdn (abs_num_le_and_den_le_of_logHeight_le (hT z hz).1)
        (abs_num_le_and_den_le_of_logHeight_le (hT z hz).2)).mono (by nlinarith)
        (by nlinarith [one_le_pow₀ (n := 3) hR])).sized_of_small (cubic_coeff_bound_le_exp n hIndexJ)
    · exact ((small_inverse_constraint i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).sized_of_small
        (cubic_coeff_bound_le_exp n hIndexJ)
  have hcard : Fintype.card (ParamVars2 d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, fF2, hSplit, u, hF, hu, hHeight⟩ := zero _ _ (ParamVars2 d n) _ hcard (by positivity) hTransfer26 ⟨u₀, hAux4⟩
  have hGStep : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.add_le_iterate 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.thousand_le_iterate n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.val_prod_le_add h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.val_prod_le_add (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.val_add_le h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.val_prod_le_add (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.val_prod_le_add (g.growth_le_step hg) hc) (by norm_num)
  have hGJ : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast hGStep
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, fF2, hSplit, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) hGStep), hF.2.trans hGJ⟩,
    split_cubic_data_of_common_zero _ hdn hE u hu ?_ fun s => (hHeight s).trans hGJ⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end ArithmeticResults.IntegralPointCounting.QuotientClosure
