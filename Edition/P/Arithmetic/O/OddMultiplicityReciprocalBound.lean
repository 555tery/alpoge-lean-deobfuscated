/- Reading edition
Combines directional valuation inequalities, summation and descent through square
approximations to bound r − 1 by the sum of reciprocals of the prescribed odd
multiplicities.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace odd_multiplicity_reciprocal_bound

def mk (a : ℝ) (b : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_mk_dim_order3 {x : Γ} (hx : x ≠ 0) : x = mk (size2 x) (-secondaryOrder x) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, size2, secondaryOrder]

theorem mk_ne_zero2 (a : ℝ) (b : ℤ) : mk a b ≠ 0 := WithZero.coe_ne_zero

theorem mk_mul_mk2 (a a' : ℝ) (b b' : ℤ) : mk a b * mk a' b' = mk (a + a') (b + b') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem mk_inv5 (a : ℝ) (b : ℤ) : (mk a b)⁻¹ = mk (-a) (-b) := by
  simp [mk]; rfl

theorem valuationOrder_mk3 (a : ℝ) (b : ℤ) : secondaryOrder (mk a b) = -b := by simp [mk, secondaryOrder]
theorem dim_mk (a : ℝ) (b : ℤ) : size2 (mk a b) = a := by simp [mk, size2]

theorem mk_le_mk_iff8 (a a' : ℝ) (b b' : ℤ) : mk a b ≤ mk a' b' ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  simp only [mk, WithZero.coe_le_coe]
  exact Prod.Lex.le_iff

theorem one_eq_mk_zero2 : (1 : Γ) = mk 0 0 := by simp [mk]; rfl

theorem valuationOrder_one7 : secondaryOrder 1 = 0 := by rw [one_eq_mk_zero2, valuationOrder_mk3]; rfl
theorem dim_one19 : size2 1 = 0 := by rw [one_eq_mk_zero2, dim_mk]

theorem valuationOrder_mul7 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  rw [eq_mk_dim_order3 hx, eq_mk_dim_order3 hy, mk_mul_mk2, valuationOrder_mk3, valuationOrder_mk3, valuationOrder_mk3]; ring

theorem valuationOrder_inv4 {x : Γ} (hx : x ≠ 0) : secondaryOrder x⁻¹ = -secondaryOrder x := by
  rw [eq_mk_dim_order3 hx, mk_inv5, valuationOrder_mk3, valuationOrder_mk3]

theorem valuationOrder_div2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x / y) = secondaryOrder x - secondaryOrder y := by
  rw [div_eq_mul_inv, valuationOrder_mul7 hx (inv_ne_zero hy), valuationOrder_inv4 hy]; ring

theorem valuationOrder_pow5 {x : Γ} (hx : x ≠ 0) (n : ℕ) : secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero => simp [valuationOrder_one7]
  | succ n ih => rw [pow_succ, valuationOrder_mul7 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem valuation_order_prod {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, f i ≠ 0) :
    secondaryOrder (∏ i ∈ s, f i) = ∑ i ∈ s, secondaryOrder (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [valuationOrder_one7]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, valuationOrder_mul7 (hf a) (Finset.prod_ne_zero_iff.mpr
      fun i _ => hf i), ih]

theorem le_iff_dim_lt_or_eq2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y ≤ secondaryOrder x) := by
  conv_lhs => rw [eq_mk_dim_order3 hx, eq_mk_dim_order3 hy]
  rw [mk_le_mk_iff8]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;>
    first | exact Or.inl h | exact Or.inr ⟨h1, by omega⟩

theorem lt_iff_dim_lt_or_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x) := by
  rw [← not_le, le_iff_dim_lt_or_eq2 hy hx]
  constructor
  · intro h
    rcases lt_trichotomy (size2 x) (size2 y) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by by_contra h2; exact h (Or.inr ⟨h1.symm, by omega⟩)⟩
    · exact absurd (Or.inl h1) h
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨hFirst, h2'⟩) <;> linarith

end odd_multiplicity_reciprocal_bound

namespace odd_multiplicity_reciprocal_bound

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)

theorem base_eq_mk_dim_zero {g : F} (hg : g ≠ 0) : S.projectedUnitValuation g = mk (size2 (S.projectedUnitValuation g)) 0 := by
  conv_lhs => rw [eq_mk_dim_order3 ((Valuation.ne_zero_iff _).mpr hg)]
  rw [S.real2]; rfl

theorem base_lt_iff_dim_lt {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    S.projectedUnitValuation x < S.projectedUnitValuation y ↔ size2 (S.projectedUnitValuation x) <
        size2 (S.projectedUnitValuation y) := by
  rw [lt_iff_dim_lt_or_eq ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.real2, S.real2]
  simp

theorem base_eq_one_iff_dim_eq_zero {x : F} (hx : x ≠ 0) : S.projectedUnitValuation x = 1 ↔ size2 (S.projectedUnitValuation x) = 0 := by
  constructor
  · intro h; rw [h, dim_one19]
  · intro h; rw [base_eq_mk_dim_zero S hx, h, one_eq_mk_zero2]

theorem direction_lt_of_base_lt7 {x y : F} (h : S.projectedUnitValuation x < S.projectedUnitValuation y) (d :
    S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx; rw [map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  rw [base_lt_iff_dim_lt S hx hy] at h
  rw [lt_iff_dim_lt_or_eq ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.size, S.size]
  exact Or.inl h

theorem direction_order_eq_of_small_sub {x y : F} (h : S.projectedUnitValuation (x - y) < S.projectedUnitValuation y) (d : S.Dir) :
    secondaryOrder (S.w d x) = secondaryOrder (S.w d y) := by
  have := direction_lt_of_base_lt7 S h d
  rw [Valuation.map_eq_of_sub_lt (S.w d) this]

theorem direction_le_one_iff_order_nonneg {g : F} (hg : S.projectedUnitValuation g = 1) (d : S.Dir) : S.w d g ≤ 1 ↔
    0 ≤ secondaryOrder (S.w d g) := by
  have hStepAux5 : g ≠ 0 := by rintro rfl; simp at hg
  rw [le_iff_dim_lt_or_eq2 ((Valuation.ne_zero_iff _).mpr hStepAux5) one_ne_zero, valuationOrder_one7, dim_one19, S.size, hg, dim_one19]
  simp

theorem direction_lt_one_iff_order_pos {g : F} (hg : S.projectedUnitValuation g = 1) (d : S.Dir) : S.w d g < 1 ↔
    0 < secondaryOrder (S.w d g) := by
  have hStepAux5 : g ≠ 0 := by rintro rfl; simp at hg
  rw [lt_iff_dim_lt_or_eq ((Valuation.ne_zero_iff _).mpr hStepAux5) one_ne_zero, valuationOrder_one7, dim_one19, S.size, hg, dim_one19]
  simp

theorem direction_const_le_one {c : K} (hc : S.projectedUnitValuation (algebraMap K F c) ≤ 1) (d : S.Dir) :
    S.w d (algebraMap K F c) ≤ 1 := by
  by_cases c0 : c = 0
  · simp [c0]
  have h0 : algebraMap K F c ≠ 0 := by simpa using c0
  have hc' : size2 (S.projectedUnitValuation (algebraMap K F c)) ≤ 0 := by
    rw [le_iff_dim_lt_or_eq2 ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, dim_one19] at hc
    rcases hc with h | h
    · exact h.le
    · exact h.1.le
  rw [le_iff_dim_lt_or_eq2 ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, dim_one19, valuationOrder_one7, S.size, S.const]
  rcases hc'.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem direction_const_eq_one {c : K} (hc : S.projectedUnitValuation (algebraMap K F c) = 1) (d : S.Dir) :
    S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by rintro h; rw [h] at hc; simp at hc
  rw [eq_mk_dim_order3 ((Valuation.ne_zero_iff _).mpr h0), S.size, S.const, hc, dim_one19, one_eq_mk_zero2]; rfl

theorem direction_const_lt_of_order_neg {g : F} (hg : S.projectedUnitValuation g = 1) {d : S.Dir} (hd :
    secondaryOrder (S.w d g) < 0) {c : K}
    (hc : S.projectedUnitValuation (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) < S.w d g := by
  have h1 : 1 < S.w d g := by
    rw [← not_le, direction_le_one_iff_order_nonneg S hg]; omega
  exact lt_of_le_of_lt (direction_const_le_one S hc d) h1

end odd_multiplicity_reciprocal_bound

namespace odd_multiplicity_reciprocal_bound

theorem weighted_order_count_bound (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (hk : ∀ i, 0 < k i) (hl : 0 < l) (X : Prop)
    (o hLocal13 : ℤ) (mulVec_mem : Fin r → ℤ) (hUpperEstimate : o < 0 → ∀ i, mulVec_mem i = o) (hnon : 0 ≤ o → ∀ i, 0 ≤ mulVec_mem i)
    (huniq : ∀ i j, 0 < mulVec_mem i → 0 < mulVec_mem j → i = j) (c1 : o - 1 ≤ hLocal13) (c2 : 0 ≤ o → 0 ≤ hLocal13)
    (finiteness_branch_of_auxiliary_results : X → o ≤ hLocal13) (index_sub_one_le_bound : ∀ i,
        mulVec_mem i - 1 ≤ hLocal13) (index_le_bound : X → ∀ i, mulVec_mem i ≤ hLocal13)
    (coordWeight : ¬X → (o < 0 → (l : ℤ) ∣ o) ∧ ∀ i, 0 < mulVec_mem i → (k i : ℤ) ∣ mulVec_mem i) :
    ((r : ℚ) - 1) * ((max 0 (-o) : ℤ) : ℚ) - ((max 0 (-o) : ℤ) : ℚ) / l -
      ∑ i, ((max 0 (mulVec_mem i) : ℤ) : ℚ) / k i ≤ ((hLocal13 - ∑ i, mulVec_mem i : ℤ) : ℚ) := by
  have hlq : (0 : ℚ) < l := by exact_mod_cast hl
  rcases lt_or_ge o 0 with ho | ho
  · have hOpenImmersion := hUpperEstimate ho
    have hDataZ : ∀ i, ((max 0 (mulVec_mem i) : ℤ) : ℚ) / k i = 0 := fun i => by
      rw [hOpenImmersion i, max_eq_left ho.le]; simp
    rw [Finset.sum_eq_zero (fun i _ => hDataZ i)]
    simp only [hOpenImmersion, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [max_eq_right (by omega)]
    push_cast
    by_cases hX : X
    · have := finiteness_branch_of_auxiliary_results hX
      have : (0 : ℚ) ≤ (-(o : ℚ)) / l :=
        div_nonneg (by exact_mod_cast (by omega : (0:ℤ) ≤ -o)) hlq.le
      have : (o : ℚ) ≤ hLocal13 := by exact_mod_cast finiteness_branch_of_auxiliary_results hX
      nlinarith
    · have hd := (coordWeight hX).1 ho
      have hle : (l : ℤ) ≤ -o := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hd)
      have : (1 : ℚ) ≤ (-(o : ℚ)) / l := by
        rw [le_div_iff₀ hlq, one_mul]; exact_mod_cast hle
      have : (o : ℚ) - 1 ≤ hLocal13 := by exact_mod_cast c1
      nlinarith
  · rw [max_eq_left (by omega)]
    simp only [Int.cast_zero, mul_zero, zero_div, zero_sub]
    by_cases hex : ∃ i, 0 < mulVec_mem i
    · obtain ⟨i, hi⟩ := hex
      have hj : ∀ j, j ≠ i → mulVec_mem j = 0 := fun j hji => by
        have := hnon ho j
        by_contra h0
        exact hji (huniq j i (by omega) hi)
      have hs : ∑ j, mulVec_mem j = mulVec_mem i := Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)
      have hs' : ∑ j, ((max 0 (mulVec_mem j) : ℤ) : ℚ) / k j = (mulVec_mem i : ℚ) / k i := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji]; simp) (by simp),
          max_eq_right hi.le]
      rw [hs, hs']
      have hkEq : (0 : ℚ) < k i := by exact_mod_cast hk i
      push_cast
      by_cases hX : X
      · have : (mulVec_mem i : ℚ) ≤ hLocal13 := by exact_mod_cast index_le_bound hX i
        have : (0 : ℚ) ≤ (mulVec_mem i : ℚ) /      k i := div_nonneg (by exact_mod_cast hi.le) hkEq.le
        linarith
      · have hd := (coordWeight hX).2 i hi
        have hle : (k i : ℤ) ≤ mulVec_mem i := Int.le_of_dvd hi hd
        have : (1 : ℚ) ≤ (mulVec_mem i : ℚ) / k i := by
          rw [le_div_iff₀ hkEq, one_mul]; exact_mod_cast hle
        have : (mulVec_mem i : ℚ) - 1 ≤ hLocal13 := by exact_mod_cast index_sub_one_le_bound i
        linarith
    · push Not at hex
      have h0 : ∀ i, mulVec_mem i = 0 := fun i => le_antisymm (hex i) (hnon ho i)
      simp only [h0, max_self, Int.cast_zero, zero_div, Finset.sum_const_zero, sub_zero, neg_zero]
      exact_mod_cast c2 ho

end odd_multiplicity_reciprocal_bound

namespace odd_multiplicity_reciprocal_bound

theorem reciprocal_bound_of_sum_estimates {Dir : Type} (s : Finset Dir) (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (P H : Dir → ℚ)
    (Z : Fin r → Dir → ℚ) (hP : ∀ d, 0 ≤ P d) (d0 : Dir) (hdNonneg : d0 ∈ s) (hP0 : 0 < P d0)
    (hH : ∑ d ∈ s, H d = 0) (hDataZ : ∀ i, ∑ d ∈ s, Z i d = ∑ d ∈ s, P d)
    (hPoint4 : ∀ d, ((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i ≤ H d) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  set N := ∑ d ∈ s, P d with hN
  have hNPos : 0 < N := lt_of_lt_of_le hP0 (Finset.single_le_sum (fun d _ => hP d) hdNonneg)
  have E : ∑ d ∈ s, (((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i) =
      N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) := by
    have h1 : ∑ d ∈ s, ((r : ℚ) - 1) * P d = ((r : ℚ) - 1) * N := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ d ∈ s, P d / l = N / l := (Finset.sum_div _ _ _).symm
    have h3 : ∑ d ∈ s, ∑ i, Z i d / k i = ∑ i, N / k i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_div, hDataZ]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have h4 : N * ∑ i, (1 : ℚ) / k i = ∑ i, N / k i := by
      rw [Finset.mul_sum]; simp only [mul_one_div]
    linear_combination h4
  have hle : N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) ≤ 0 := by
    rw [← E, ← hH]; exact Finset.sum_le_sum fun d _ => hPoint4 d
  by_contra hq
  have : 0 < (r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i := by linarith
  have := mul_pos hNPos this
  linarith

end odd_multiplicity_reciprocal_bound

namespace odd_multiplicity_reciprocal_bound

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)

def IsDerivativeControlParameter (X : Set S.Dir) (t : F) : Prop := IsDerivativeControlParameter2 S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.projectedUnitValuation (D g * t) = S.projectedUnitValuation g * S.projectedUnitValuation (D t) →
    ∀ d, secondaryOrder (S.w d g) - 1 ≤ secondaryOrder (S.w d (D g)) ∧ (0 ≤ secondaryOrder (S.w d g) → 0 ≤ secondaryOrder (S.w d (D g))) ∧
      (d ∈ X → secondaryOrder (S.w d g) ≤ secondaryOrder (S.w d (D g)))

theorem base_sub_const_eq_one_of_order_neg {g : F} (hg : S.projectedUnitValuation g = 1) {d0 : S.Dir} (hdNonneg :
    secondaryOrder (S.w d0 g) < 0) {c : K}
    (hc : S.projectedUnitValuation (algebraMap K F c) ≤ 1) : S.projectedUnitValuation (g - algebraMap K F c) = 1 := by
  have e : S.w d0 (g - algebraMap K F c) = S.w d0 g := by
    apply Valuation.map_eq_of_sub_lt
    rw [show g - algebraMap K F c - g = -algebraMap K F c by ring, Valuation.map_neg]
    exact direction_const_lt_of_order_neg S hg hdNonneg hc
  have hStepAux5 : S.w d0 g ≠ 0 := by
    intro h0; rw [h0, secondaryOrder] at hdNonneg; simp at hdNonneg
  have h0 : g - algebraMap K F c ≠ 0 := by
    intro h; rw [h, map_zero] at e; exact hStepAux5 e.symm
  rw [base_eq_one_iff_dim_eq_zero S h0, ← S.size d0, e, S.size, hg, dim_one19]

theorem sub_one_le_sum_inv_odd_multiplicities (X : Set S.Dir) {t : F} (hT : IsDerivativeControlParameter S X t)
    {g : F} (hg : S.projectedUnitValuation g = 1) {d0 : S.Dir}
    (hdNonneg : secondaryOrder (S.w d0 g) < 0) {r : ℕ} (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ)
    (hk : ∀ i, Odd (k i)) (hl : Odd l)
    (hc : ∀ i, S.projectedUnitValuation (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j →
        S.projectedUnitValuation (algebraMap K F (c i - c j)) = 1)
    (hDivEq2 : ∀ d, d ∉ X → (secondaryOrder (S.w d g) < 0 → (l : ℤ) ∣ secondaryOrder (S.w d g)) ∧ ∀ i,
      0 < secondaryOrder (S.w d (g - algebraMap K F (c i))) → (k i : ℤ) ∣ secondaryOrder (S.w d (g - algebraMap K F (c i))))
    (hMainAux : S.projectedUnitValuation (D g * t) = S.projectedUnitValuation g * S.projectedUnitValuation (D t)) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  obtain ⟨_, ht, order_deriv_bounds⟩ := hT
  have hStepAux5 : g ≠ 0 := by rintro rfl; simp at hg
  set gi : Fin r → F := fun i => g - algebraMap K F (c i) with hgi
  have hgiVal : ∀ i, S.projectedUnitValuation (gi i) = 1 := fun i => base_sub_const_eq_one_of_order_neg S hg hdNonneg (hc i).1
  have hgiNe : ∀ i, gi i ≠ 0 := fun i h => by have := hgiVal i; rw [h] at this; simp at this
  have hDgi : ∀ i, D (gi i) = D g := fun i => by simp [hgi]
  have hDtVal : S.projectedUnitValuation (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have hDgNe : D g ≠ 0 := by
    intro h0; rw [h0, zero_mul, map_zero, hg, one_mul] at hMainAux; exact hDtVal hMainAux.symm
  have cg := order_deriv_bounds g hStepAux5 hMainAux
  have hOrderBounds : ∀ i d, secondaryOrder (S.w d (gi i)) - 1 ≤ secondaryOrder (S.w d (D g)) ∧
      (0 ≤ secondaryOrder (S.w d (gi i)) → 0 ≤ secondaryOrder (S.w d (D g))) ∧
      (d ∈ X → secondaryOrder (S.w d (gi i)) ≤ secondaryOrder (S.w d (D g))) := fun i d => by
    have := order_deriv_bounds (gi i) (hgiNe i) (by rw [hDgi i, hgiVal i, ← hg]; exact hMainAux) d
    rwa [hDgi i] at this
  set h := D g / ∏ i, gi i with hh
  have fixedProj : ∏ i, gi i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hgiNe i
  have h0 : h ≠ 0 := div_ne_zero hDgNe fixedProj
  have nz : ∀ d {x : F}, x ≠ 0 → S.w d x ≠ 0 := fun d x hx => (Valuation.ne_zero_iff _).mpr hx
  have hBlockH : ∀ d, secondaryOrder (S.w d h) = secondaryOrder (S.w d (D g)) - ∑ i, secondaryOrder (S.w d (gi i)) := by
    intro d
    rw [hh, map_div₀, valuationOrder_div2 (nz d hDgNe) (nz d fixedProj), map_prod, valuation_order_prod _ _ fun i => nz d (hgiNe i)]
  have pole : ∀ d, secondaryOrder (S.w d g) < 0 → ∀ i, secondaryOrder (S.w d (gi i)) = secondaryOrder (S.w d g) := by
    intro d hd i
    congr 1
    apply Valuation.map_eq_of_sub_lt
    rw [show gi i - g = -algebraMap K F (c i) by simp [hgi], Valuation.map_neg]
    exact direction_const_lt_of_order_neg S hg hd (hc i).1
  have hgiOrderNonneg : ∀ d, 0 ≤ secondaryOrder (S.w d g) → ∀ i, 0 ≤ secondaryOrder (S.w d (gi i)) := by
    intro d hd i
    rw [← direction_le_one_iff_order_nonneg S (hgiVal i)]
    have h1 := (direction_le_one_iff_order_nonneg S hg d).mpr hd
    have h2 := direction_const_le_one S (hc i).1 d
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h2)
  have uniq : ∀ d i j, 0 < secondaryOrder (S.w d (gi i)) → 0 < secondaryOrder (S.w d (gi j)) → i = j := by
    intro d i j hi hj
    by_contra hij
    rw [← direction_lt_one_iff_order_pos S (hgiVal i)] at hi
    rw [← direction_lt_one_iff_order_pos S (hgiVal j)] at hj
    have e : gi j - gi i = algebraMap K F (c i - c j) := by simp [hgi]
    have h3 := direction_const_eq_one S ((hc i).2 j hij) d
    rw [← e] at h3
    have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hj hi)
    rw [h3] at this
    exact lt_irrefl _ this
  have kpos : ∀ i, 0 < k i := fun i => (hk i).pos
  have hLevelBound : 0 < l := hl.pos
  set s : Finset S.Dir := (S.fin h).toFinset ∪ (S.fin g).toFinset ∪
    Finset.univ.biUnion fun i => (S.fin (gi i)).toFinset with hs
  have hsum : ∀ x : F, (x = h ∨ x = g ∨ ∃ i, x = gi i) → ∑ d ∈ s, secondaryOrder (S.w d x) = 0 := by
    intro x hx
    rw [← finsum_eq_sum_of_support_subset _ ?_]
    · exact S.sum x
    intro d hd
    have hd' : d ∈ {d | secondaryOrder (S.w d x) ≠ 0} := hd
    simp only [hs, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
      Set.iUnion_true, Set.mem_union, Set.mem_iUnion, Set.Finite.coe_toFinset]
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inl hd')
    · exact Or.inl (Or.inr hd')
    · exact Or.inr ⟨i, hd'⟩
  have rel : ∀ d i, max 0 (secondaryOrder (S.w d (gi i))) = secondaryOrder (S.w d (gi i)) + max 0 (-secondaryOrder (S.w d g)) := by
    intro d i
    rcases lt_or_ge (secondaryOrder (S.w d g)) 0 with ho | ho
    · rw [pole d ho i]; omega
    · have := hgiOrderNonneg d ho i; omega
  have hdMem4 : d0 ∈ s := by
    simp only [hs, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr (show secondaryOrder (S.w d0 g) ≠ 0 by omega))
  refine reciprocal_bound_of_sum_estimates s r k l (fun d => ((max 0 (-secondaryOrder (S.w d g)) : ℤ) : ℚ)) (fun d =>
      (secondaryOrder (S.w d h) : ℚ))
    (fun i d => ((max 0 (secondaryOrder (S.w d (gi i))) : ℤ) : ℚ)) (fun d => by exact_mod_cast le_max_left _ _)
    d0 hdMem4 (by exact_mod_cast (show 0 < max 0 (-secondaryOrder (S.w d0 g)) by omega)) ?_ ?_ ?_
  · have := hsum h (Or.inl rfl)
    exact_mod_cast this
  · intro i
    have := hsum (gi i) (Or.inr (Or.inr ⟨i, rfl⟩))
    simp only [rel]
    push_cast
    rw [Finset.sum_add_distrib]
    have h' : ∑ d ∈ s, (secondaryOrder (S.w d (gi i)) : ℚ) = 0 := by exact_mod_cast this
    rw [h', zero_add]
  · intro d
    have := weighted_order_count_bound r k l kpos hLevelBound (d ∈ X) (secondaryOrder (S.w d g)) (secondaryOrder (S.w d (D g)))
      (fun i => secondaryOrder (S.w d (gi i))) (pole d) (hgiOrderNonneg d) (uniq d) (cg d).1 (cg d).2.1 (cg d).2.2
      (fun i => (hOrderBounds i d).1) (fun hX i => (hOrderBounds i d).2.2 hX) (fun hX => hDivEq2 d hX)
    rw [← hBlockH d] at this
    exact this

end odd_multiplicity_reciprocal_bound

namespace odd_multiplicity_reciprocal_bound

theorem odd_dvd_of_dvd_two_mul {n : ℕ} (hn : Odd n) {m : ℤ} (h : (n : ℤ) ∣ 2 * m) : (n : ℤ) ∣ m :=
  (Int.isCoprime_two_right.mpr (by exact_mod_cast hn.natCast)).dvd_of_dvd_mul_left h

theorem le_one_of_sq_le_one2 {x : Γ} (h : x ^ 2 ≤ 1) : x ≤ 1 := by
  by_contra h1
  have h1 : 1 < x := lt_of_not_ge h1
  have : 1 * x ≤ x * x := mul_le_mul_left h1.le x
  rw [one_mul, ← sq] at this
  exact absurd (lt_of_lt_of_le h1 this) (not_lt.mpr h)

theorem eq_one_of_sq_eq_one {x : Γ} (h : x ^ 2 = 1) : x = 1 := by
  refine le_antisymm (le_one_of_sq_le_one2 h.le) ?_
  by_contra h1
  have h1 : x < 1 := lt_of_not_ge h1
  have : x * x ≤ x * 1 := mul_le_mul_right h1.le x
  rw [mul_one, ← sq, h] at this
  exact absurd (lt_of_le_of_lt this h1) (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)

theorem base_two_lt_one2 : S.projectedUnitValuation (2 : F) < 1 := by
  have := S.small; simpa using this

theorem base_two_mul_lt_one {x : F} (hx : S.projectedUnitValuation x ≤ 1) : S.projectedUnitValuation (2 * x) < 1 := by
  rw [map_mul]
  calc S.projectedUnitValuation 2 * S.projectedUnitValuation x ≤ S.projectedUnitValuation 2 * 1 := mul_le_mul_right hx _
    _ = S.projectedUnitValuation 2 := mul_one _
    _ < 1 := base_two_lt_one2 S

theorem exists_sq_approx_of_not_multiplicative {X : Set S.Dir} {t : F} (hT : IsDerivativeControlParameter S X t)
    {g : F} (hg : S.projectedUnitValuation g = 1)
    (hna : S.projectedUnitValuation (D g * t) ≠ S.projectedUnitValuation g * S.projectedUnitValuation (D t)) : ∃ a,
        S.projectedUnitValuation (g - a ^ 2) < 1 := by
  obtain ⟨⟨⟨_, hnorm, happ⟩, hDBound2⟩, ht, _⟩ := hT
  obtain ⟨a, b, he⟩ := happ g
  rw [hg, mul_one] at he
  have he1 := lt_of_le_of_lt he (base_two_lt_one2 S)
  set e := g - a ^ 2 - t * b ^ 2 with heDef2
  have hs1 : S.projectedUnitValuation (a ^ 2 + t * b ^ 2) = 1 := by
    rw [← hg]; apply Valuation.map_eq_of_sub_lt
    rw [show a ^ 2 + t * b ^ 2 - g = -e by rw [heDef2]; ring, Valuation.map_neg, hg]; exact he1
  rw [hnorm] at hs1
  have haAux6 : S.projectedUnitValuation a ^ 2 ≤ 1 := hs1 ▸ le_max_left _ _
  have hb2 : S.projectedUnitValuation t * S.projectedUnitValuation b ^ 2 ≤ 1 := hs1 ▸ le_max_right _ _
  have hA7 := le_one_of_sq_le_one2 haAux6
  have vector_field_vanishes_of_kernel : S.projectedUnitValuation (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have hDtValPos : 0 < S.projectedUnitValuation (D t) := zero_lt_iff.mpr vector_field_vanishes_of_kernel
  have htBound5 : S.projectedUnitValuation (t * b ^ 2) < 1 := by
    by_contra hControl4
    have h1 : S.projectedUnitValuation (t * b ^ 2) = 1 := by
      rw [map_mul, map_pow] at hControl4 ⊢; exact le_antisymm hb2 (not_lt.mp hControl4)
    apply hna
    rw [hg, one_mul]
    have hKey : D g * t = (D e * t + 2 * a * (D a * t) + 2 * (t * b) * (D b * t)) +
        (t * b ^ 2) * D t := by
      have : g = e + a ^ 2 + t * b ^ 2 := by rw [heDef2]; ring
      rw [this, map_add, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul]
      ring
    rw [hKey, Valuation.map_add_eq_of_lt_right, map_mul, h1, one_mul]
    rw [map_mul, h1, one_mul]
    have hTwoMulLt : ∀ y : Γ, y ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation (D t) →
        y < S.projectedUnitValuation (D t) := fun y hy =>
      lt_of_le_of_lt hy (by
        calc S.projectedUnitValuation 2 * S.projectedUnitValuation (D t) < 1 * S.projectedUnitValuation (D t) :=
            mul_lt_mul_of_pos_right (base_two_lt_one2 S) hDtValPos
          _ = S.projectedUnitValuation (D t) := one_mul _)
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · calc S.projectedUnitValuation (D e * t) ≤ S.projectedUnitValuation e * S.projectedUnitValuation (D t) := hDBound2 e
        _ < 1 * S.projectedUnitValuation (D t) := mul_lt_mul_of_pos_right he1 hDtValPos
        _ = S.projectedUnitValuation (D t) := one_mul _
    · apply hTwoMulLt
      rw [map_mul, map_mul]
      calc S.projectedUnitValuation 2 * S.projectedUnitValuation a * S.projectedUnitValuation (D a * t) ≤
          S.projectedUnitValuation 2 * S.projectedUnitValuation a * (S.projectedUnitValuation a *
          S.projectedUnitValuation (D t)) :=
            mul_le_mul_right (hDBound2 a) _
        _ = S.projectedUnitValuation 2 * (S.projectedUnitValuation a ^ 2 * S.projectedUnitValuation (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.projectedUnitValuation 2 * (1 * S.projectedUnitValuation (D t)) := mul_le_mul_right (mul_le_mul_left haAux6 _) _
        _ = S.projectedUnitValuation 2 * S.projectedUnitValuation (D t) := by rw [one_mul]
    · apply hTwoMulLt
      rw [map_mul, map_mul, map_mul]
      calc S.projectedUnitValuation 2 * (S.projectedUnitValuation t * S.projectedUnitValuation b) * S.projectedUnitValuation (D b * t) ≤
            S.projectedUnitValuation 2 * (S.projectedUnitValuation t * S.projectedUnitValuation b) *
                (S.projectedUnitValuation b * S.projectedUnitValuation (D t)) := mul_le_mul_right (hDBound2 b) _
        _ = S.projectedUnitValuation 2 * ((S.projectedUnitValuation t * S.projectedUnitValuation b ^ 2) *
            S.projectedUnitValuation (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.projectedUnitValuation 2 * (1 * S.projectedUnitValuation (D t)) := mul_le_mul_right (mul_le_mul_left hb2 _) _
        _ = S.projectedUnitValuation 2 * S.projectedUnitValuation (D t) := by rw [one_mul]
  refine ⟨a, ?_⟩
  rw [show g - a ^ 2 = e + t * b ^ 2 by rw [heDef2]; ring]
  exact Valuation.map_add_lt _ he1 htBound5

end odd_multiplicity_reciprocal_bound

namespace odd_multiplicity_reciprocal_bound

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)

theorem base_unit_and_order_of_sq_approx {x y : F} (hx : S.projectedUnitValuation x = 1) (h : S.projectedUnitValuation (x - y ^ 2) < 1) :
    S.projectedUnitValuation y = 1 ∧ ∀ d, secondaryOrder (S.w d x) = 2 * secondaryOrder (S.w d y) := by
  have h2 : S.projectedUnitValuation (y ^ 2) = 1 := by
    rw [← hx]; apply Valuation.map_eq_of_sub_lt
    rw [show y ^ 2 - x = -(x - y ^ 2) by ring, Valuation.map_neg, hx]; exact h
  have one_le_y : S.projectedUnitValuation y = 1 := eq_one_of_sq_eq_one (by rw [← map_pow]; exact h2)
  have hyPos : y ≠ 0 := by rintro rfl; simp at one_le_y
  refine ⟨one_le_y, fun d => ?_⟩
  rw [direction_order_eq_of_small_sub S (by rw [h2]; exact h) d, map_pow,
    valuationOrder_pow5 ((Valuation.ne_zero_iff _).mpr hyPos) 2]
  push_cast; ring

theorem sq_approx_sub_sq {a A g : F} (hA : S.projectedUnitValuation A ≤ 1) (ha : S.projectedUnitValuation a ≤
    1) (hga : S.projectedUnitValuation (g - a ^ 2) < 1) :
    S.projectedUnitValuation (g - A ^ 2 - (a - A) ^ 2) < 1 := by
  rw [show g - A ^ 2 - (a - A) ^ 2 = (g - a ^ 2) + 2 * (A * (a - A)) by ring]
  refine Valuation.map_add_lt _ hga (base_two_mul_lt_one S ?_)
  rw [map_mul]
  calc S.projectedUnitValuation A * S.projectedUnitValuation (a - A) ≤ S.projectedUnitValuation A * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le ha hA)) _
    _ = S.projectedUnitValuation A := mul_one _
    _ ≤ 1 := hA

theorem base_sub_eq_one_of_sq_sub_sq {B C : F} (hB : S.projectedUnitValuation B ≤ 1) (hC : S.projectedUnitValuation C ≤
    1) (h : S.projectedUnitValuation (B ^ 2 - C ^ 2) = 1) :
    S.projectedUnitValuation (B - C) = 1 := by
  apply eq_one_of_sq_eq_one
  rw [← map_pow, ← h]
  apply Valuation.map_eq_of_sub_lt
  rw [show (B - C) ^ 2 - (B ^ 2 - C ^ 2) = 2 * (C * (C - B)) by ring, h]
  refine base_two_mul_lt_one S ?_
  rw [map_mul]
  calc S.projectedUnitValuation C * S.projectedUnitValuation (C - B) ≤ S.projectedUnitValuation C * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le hC hB)) _
    _ = S.projectedUnitValuation C := mul_one _
    _ ≤ 1 := hC

theorem sub_one_le_sum_inv_of_pole_order [IsAlgClosed K] (X : Set S.Dir) {t : F} (hT : IsDerivativeControlParameter S X t)
    {r : ℕ} (k : Fin r → ℕ)
    (l : ℕ) (hk : ∀ i, Odd (k i)) (hl : Odd l) (d0 : S.Dir) (n : ℕ) :
    ∀ (g : F) (c : Fin r → K), S.projectedUnitValuation g = 1 → secondaryOrder (S.w d0 g) = -(n : ℤ) → 0 < n →
    (∀ i, S.projectedUnitValuation (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.projectedUnitValuation (algebraMap K F (c i - c j)) = 1) →
    (∀ d, d ∉ X → (secondaryOrder (S.w d g) < 0 → (l : ℤ) ∣ secondaryOrder (S.w d g)) ∧ ∀ i,
      0 < secondaryOrder (S.w d (g - algebraMap K F (c i))) →
        (k i : ℤ) ∣ secondaryOrder (S.w d (g - algebraMap K F (c i)))) →
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g c hg hn pos_self_pairing hc hDivEq2
  by_cases hMainAux : S.projectedUnitValuation (D g * t) = S.projectedUnitValuation g * S.projectedUnitValuation (D t)
  · exact sub_one_le_sum_inv_odd_multiplicities S X hT hg (d0 := d0) (by omega) c k l hk hl hc hDivEq2 hMainAux
  obtain ⟨a, ha⟩ := exists_sq_approx_of_not_multiplicative S hT hg hMainAux
  obtain ⟨a1, hga⟩ := base_unit_and_order_of_sq_approx S hg ha
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (n := 2) two_pos
  have hCeilBound3 : ∀ i, algebraMap K F (c i) = algebraMap K F (s i) ^ 2 := fun i => by
    rw [← hs i, map_pow]
  have hA1 : ∀ i, S.projectedUnitValuation (algebraMap K F (s i)) ≤ 1 := fun i =>
    le_one_of_sq_le_one2 (by rw [← map_pow, ← hCeilBound3]; exact (hc i).1)
  have hSign5 : ∀ i d, secondaryOrder (S.w d (g - algebraMap K F (c i))) =
      2 * secondaryOrder (S.w d (a - algebraMap K F (s i))) := fun i d => by
    have hu := base_sub_const_eq_one_of_order_neg S hg (show secondaryOrder (S.w d0 g) < 0 by omega) (hc i).1
    rw [hCeilBound3 i] at hu ⊢
    exact (base_unit_and_order_of_sq_approx S hu (sq_approx_sub_sq S (hA1 i) a1.le ha)).2 d
  have hm : secondaryOrder (S.w d0 a) = -((n / 2 : ℕ) : ℤ) := by have := hga d0; omega
  have h0 := hga d0
  refine ih (n / 2) (by omega) a s a1 hm (by omega) ?_ ?_
  · intro i
    refine ⟨hA1 i, fun j hij => ?_⟩
    rw [map_sub]
    apply base_sub_eq_one_of_sq_sub_sq S (hA1 i) (hA1 j)
    rw [← hCeilBound3, ← hCeilBound3, ← map_sub]
    exact (hc i).2 j hij
  · intro d hd
    obtain ⟨h1, h2⟩ := hDivEq2 d hd
    refine ⟨fun hneg => odd_dvd_of_dvd_two_mul hl ?_, fun i hpos => odd_dvd_of_dvd_two_mul (hk i) ?_⟩
    · rw [← hga d]; exact h1 (by rw [hga d]; omega)
    · rw [← hSign5 i d]; exact h2 i (by rw [hSign5 i d]; omega)

end odd_multiplicity_reciprocal_bound

theorem odd_multiplicity_reciprocal_bound : OddRamificationReciprocalBound := by
  intro K F _ _ _ _ _ D u _ S X g r c k l hC hg hnc hk hl hc _ hDivEq2
  obtain ⟨t, hT⟩ := hC
  obtain ⟨d0, hdNonneg⟩ : ∃ d0, secondaryOrder (S.w d0 g) < 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := S.regular g fun d => (odd_multiplicity_reciprocal_bound.direction_le_one_iff_order_nonneg S hg d).mpr (h d)
    exact hnc a ha
  exact odd_multiplicity_reciprocal_bound.sub_one_le_sum_inv_of_pole_order S X hT k l hk hl d0 (-secondaryOrder
      (S.w d0 g)).toNat g c hg (by omega) (by omega) hc
    hDivEq2

end ArithmeticCore.DiophantineExamples
