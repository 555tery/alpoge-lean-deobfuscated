/- Reading edition
Combines discrete valuation bounds for differential expressions with a gap of seven
between distinct minimal and larger orders to obtain nonnegativity and divisibility in the
equality case.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace nonneg_order_and_seven_dvd_of_eq

section

theorem eq_lex_of_dim_zero2 (γ : Γ) (h : γ ≠ 0) (h0 : size2 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0:ℝ), -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 ⊢
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext <;> simp [h0]

theorem valuation_order_pow18 (γ : Γ) (n : ℕ) : secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp only [pow_zero, secondaryOrder]
      split_ifs with h
      · simp
      · exact rfl
    · simp [secondaryOrder]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_pow]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_pow]
  simp

theorem zpow_eq_lex_of_order_one (γ : Γ) (h : γ ≠ 0) (h0 : size2 γ = 0) (h1 : secondaryOrder γ = 1) (n : ℤ) :
    γ ^ n = ((Multiplicative.ofAdd (toLex ((0:ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [eq_lex_of_dim_zero2 γ h h0, h1, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 1
  change toLex (n • ((0:ℝ), (-1:ℤ))) = _
  simp
  rfl

variable {F : Type} [Field F] {v : Valuation F Γ} {t : F}

theorem valuation_ne_zero_of_order_one (ht : secondaryOrder (v t) = 1) : v t ≠ 0 := by
  intro h; rw [h] at ht; simp [secondaryOrder] at ht

theorem order_uniformizer_zpow (hWitness : ∀ g, size2 (v g) = 0) (ht : secondaryOrder (v t) = 1) (n : ℤ) :
    secondaryOrder (v t ^ n) = n := by
  rw [zpow_eq_lex_of_order_one _ (valuation_ne_zero_of_order_one ht) (hWitness t) ht n]
  simp [secondaryOrder]

theorem uniformizer_value_lt_one2 (hWitness : ∀ g, size2 (v g) = 0) (ht : secondaryOrder (v t) = 1) : v t < 1 := by
  have := zpow_eq_lex_of_order_one _ (valuation_ne_zero_of_order_one ht) (hWitness t) ht 1
  rw [zpow_one] at this
  rw [this, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  change toLex ((0:ℝ), (-1:ℤ)) < toLex (0, 0)
  rw [Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, by norm_num⟩

theorem valuation_eq_zpow_order (hWitness : ∀ g, size2 (v g) = 0) (ht : secondaryOrder (v t) = 1) {g : F} (hg : g ≠ 0) :
    v g = v t ^ secondaryOrder (v g) := by
  rw [zpow_eq_lex_of_order_one _ (valuation_ne_zero_of_order_one ht) (hWitness t) ht,
      ← eq_lex_of_dim_zero2 _ ((map_ne_zero v).mpr hg) (hWitness g)]

theorem valuation_le_zpow_iff_le_order2 (hWitness : ∀ g, size2 (v g) = 0) (ht : secondaryOrder (v t) = 1) {g : F} (hg : g ≠ 0) (n : ℤ) :
    v g ≤ v t ^ n ↔ n ≤ secondaryOrder (v g) := by
  rw [valuation_eq_zpow_order hWitness ht hg, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (valuation_ne_zero_of_order_one ht))
      (uniformizer_value_lt_one2 hWitness ht),
    ← valuation_eq_zpow_order hWitness ht hg]

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ} {t : F}

structure DiscreteValuationBounds (D : Derivation K F F) (δ q : F → F) (v : Valuation F Γ) (t : F) : Prop where
  exp_factorization_near_one : ∀ g, size2 (v g) = 0
  ht : secondaryOrder (v t) = 1
  hD : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧ -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  hq : ∀ g, v (q g) ≤ v g ^ 2
  two : v 2 = 1

section
variable (ht : secondaryOrder (v t) = 1) (hWitness : ∀ g, size2 (v g) = 0)
include ht hWitness

theorem valuation_mul_le_zpow_add {x y : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) :
    v (x * y) ≤ v t ^ (a + b) := by
  rw [map_mul, zpow_add₀ (valuation_ne_zero_of_order_one ht)]; exact mul_le_mul' hx hy

theorem valuation_le_zpow_of_exponent_le {x : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hb : b ≤ a) : v x ≤ v t ^ b :=
  hx.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (valuation_ne_zero_of_order_one ht))
      (uniformizer_value_lt_one2 hWitness ht).le hb)

theorem valuation_add_le_zpow {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x + y) ≤ v t ^ c :=
  v.map_add_le (valuation_le_zpow_of_exponent_le ht hWitness hx ha) (valuation_le_zpow_of_exponent_le ht hWitness hy hb)

theorem valuation_sub_le_zpow {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x - y) ≤ v t ^ c :=
  v.map_sub_le (valuation_le_zpow_of_exponent_le ht hWitness hx ha) (valuation_le_zpow_of_exponent_le ht hWitness hy hb)

theorem valuation_pow_le_zpow_mul {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) (n : ℕ) : v (x ^ n) ≤ v t ^ (n * a) := by
  rw [map_pow, mul_comm, zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ zero_le hx n

theorem val_le_uniformizer_pow_order {g : F} (hg : g ≠ 0) : v g ≤ v t ^ secondaryOrder (v g) :=
    le_of_eq (valuation_eq_zpow_order hWitness ht hg)

theorem val_inv_le_uniformizer_neg_order {g : F} (hg : g ≠ 0) : v g⁻¹ ≤ v t ^ (-secondaryOrder (v g)) := by
  rw [map_inv₀, valuation_eq_zpow_order hWitness ht hg, zpow_neg, order_uniformizer_zpow hWitness ht]

end

variable {D : Derivation K F F} {δ q : F → F}

theorem valuation_div_two_le_zpow (e : DiscreteValuationBounds D δ q v t) {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) : v (x / 2) ≤ v t ^ a := by
  rw [map_div₀, e.two, div_one]; exact hx

theorem hMulShift (e : DiscreteValuationBounds D δ q v t) (g : F) : v (δ g / g) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hg))).mpr (e.hδ g)

theorem valuation_quadratic_ratio_le_zpow_zero (e : DiscreteValuationBounds D δ q v t) (g : F) : v (q g / g ^ 2) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hg)))).mpr
    (by rw [map_pow]; exact e.hq g)

theorem log_deriv_le_uniformizer_neg_pow (e : DiscreteValuationBounds D δ q v t) {g : F} (hg : g ≠ 0) (n :
    ℤ) (hn : 1 ≤ n ∨ (0 ≤ n ∧ secondaryOrder (v g) = 0)) :
    v (logDeriv2 D g) ≤ v t ^ (-n) := by
  unfold logDeriv2
  by_cases hKey : D g = 0
  · simp [hKey]
  have h12 := e.hD g hKey
  rw [map_div₀, valuation_eq_zpow_order e.exp_factorization_near_one e.ht hKey,
      valuation_eq_zpow_order e.exp_factorization_near_one e.ht hg, ← zpow_sub₀ (valuation_ne_zero_of_order_one e.ht)]
  apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (valuation_ne_zero_of_order_one e.ht))
      (uniformizer_value_lt_one2 e.exp_factorization_near_one e.ht).le
  rcases hn with hn | ⟨hn, h0⟩
  · omega
  · have := h12.1 (by omega); omega

theorem half_symbol_le_uniformizer_neg_pow (e : DiscreteValuationBounds D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (logDeriv2 D g) ≤ v t ^ (-n)) (h2 : v (logDeriv2 D h) ≤ v t ^ (-n)) : v (halfSymbol D δ g h) ≤ v t ^
        (-n) := by
  have : halfSymbol D δ g h = (δ g / g * logDeriv2 D h - δ h / h * logDeriv2 D g) / 2 := by
    unfold halfSymbol symbol logDeriv2; field_simp
  rw [this]
  refine valuation_div_two_le_zpow e (valuation_sub_le_zpow e.ht e.exp_factorization_near_one
      (valuation_mul_le_zpow_add e.ht e.exp_factorization_near_one (hMulShift e g) h2)
      (valuation_mul_le_zpow_add e.ht e.exp_factorization_near_one
      (hMulShift e h) h1) ?_ ?_) <;> omega

theorem triple_form_le_uniformizer_neg_twice (e : DiscreteValuationBounds D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (logDeriv2 D g) ≤ v t ^ (-n)) (h2 : v (logDeriv2 D h) ≤ v t ^ (-n)) :
    v (quadraticSymbol D δ q g h) ≤ v t ^ (-n + -n) := by
  have hj := half_symbol_le_uniformizer_neg_pow e hg hh h1 h2
  unfold quadraticSymbol
  have ht := e.ht; have hWitness := e.exp_factorization_near_one
  refine valuation_add_le_zpow (c := -n + -n) ht hWitness (valuation_add_le_zpow (c :=
      -n + -n) ht hWitness (valuation_add_le_zpow (c := -n + -n) ht hWitness (valuation_pow_le_zpow_mul ht hWitness hj 2)
    (valuation_mul_le_zpow_add ht hWitness (valuation_quadratic_ratio_le_zpow_zero e g)
        (valuation_pow_le_zpow_mul ht hWitness h2 2)) ?_ ?_) (valuation_mul_le_zpow_add ht hWitness
        (valuation_quadratic_ratio_le_zpow_zero e h) (valuation_pow_le_zpow_mul ht hWitness h1 2)) ?_ ?_)
    (valuation_mul_le_zpow_add ht hWitness h1 h2) ?_ ?_ <;> push_cast <;> omega

end

section

variable {F : Type} [Field F]

theorem zpow_mem_bounded_products {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (n : ℤ) (hn : |n| ≤ N) :
    x ^ n ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then n else 0, fun j => ?_, ?_⟩
  · show |(if j = i then n else 0)| ≤ _
    split_ifs <;> simp [hn]
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem exponent_eq_zero_of_prod_ne_zero {L : List F} (e : Fin L.length → ℤ) (h : ∏ i, L.get i ^ e i ≠ 0)
    (i : Fin L.length)
    (hi : L.get i = 0) : e i = 0 := by
  by_contra he
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_zpow _ he))

theorem mul_mem_bounded_products_add {L : List F} {a b : ℕ} {g h : F} (hg : g ∈ boundedLaurentProducts a L) (hh :
    h ∈ boundedLaurentProducts b L)
    (hStepAux5 : g ≠ 0)
    (h0 : h ≠ 0) : g * h ∈ boundedLaurentProducts (a + b) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', heBound2, rfl⟩ := hh
  refine ⟨e + e', fun i => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (heBound2 i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne (L.get i) 0 with hi | hi
    · simp [exponent_eq_zero_of_prod_ne_zero e hStepAux5 i hi, exponent_eq_zero_of_prod_ne_zero e' h0 i hi]
    · simp only [Pi.add_apply]; rw [zpow_add₀ hi]

theorem bounded_products_mono4 {L : List F} {a b : ℕ} (hab : a ≤ b) {g : F}
    (hg : g ∈ boundedLaurentProducts a L) : g ∈ boundedLaurentProducts b L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), rfl⟩

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}

theorem mem_bounded_products_of_mem3 {x : F} (hx : x ∈ L) : x ∈ boundedLaurentProducts 400 L := by
  have := zpow_mem_bounded_products hx (N := 400) 1 (by norm_num)
  rwa [zpow_one] at this

theorem valuation_order_div3 (hWitness : ∀ g, size2 (v g) = 0) (ht : secondaryOrder (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    secondaryOrder (v (x / y)) = secondaryOrder (v x) - secondaryOrder (v y) := by
  rw [map_div₀, valuation_eq_zpow_order hWitness ht hx, valuation_eq_zpow_order hWitness ht hy,
      ← zpow_sub₀ (valuation_ne_zero_of_order_one ht)]
  simp only [order_uniformizer_zpow hWitness ht]

theorem order_le_of_comparison_valuation_le (hWitness : ∀ g, size2 (v g) = 0) (ht : secondaryOrder (v t) = 1)
    (hT : ∀ g ∈ boundedLaurentProducts 400 L, secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (x0 : x ≠ 0) (hyPos : y ≠ 0) (hxy : w x ≤ w y) :
    secondaryOrder (v y) ≤ secondaryOrder (v x) := by
  have hm : x * y ^ (-1 : ℤ) ∈ boundedLaurentProducts 400 L := by
    have := mul_mem_bounded_products_add (zpow_mem_bounded_products hx (N := 1) 1 (by norm_num))
        (zpow_mem_bounded_products hy (N := 1) (-1)
        (by norm_num))
      (zpow_ne_zero _ x0) (zpow_ne_zero _ hyPos)
    rw [zpow_one] at this
    exact bounded_products_mono4 (by norm_num) this
  have hw : w (x * y ^ (-1 : ℤ)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr hyPos))).mpr hxy
  have hv1 := (hT _ hm).2 hw
  rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hyPos))] at hv1
  rwa [valuation_eq_zpow_order hWitness ht hyPos, valuation_le_zpow_iff_le_order2 hWitness ht x0] at hv1

theorem order_eq_of_comparison_valuation_eq (hT : ∀ g ∈ boundedLaurentProducts 400 L, secondaryOrder (w g) =
    secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hxy : w x = w y) : secondaryOrder (v x) = secondaryOrder (v y) := by
  rw [← (hT x (mem_bounded_products_of_mem3 hx)).1, ← (hT y (mem_bounded_products_of_mem3 hy)).1, hxy]

theorem le_order_of_valuation_le_zpow (hWitness : ∀ g, size2 (v g) = 0) (ht : secondaryOrder (v t) = 1)
    (hT : ∀ g ∈ boundedLaurentProducts 400 L, secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {X : F} (hX : X ∈ boundedLaurentProducts 400 L) (hNonneg7 : X ≠ 0) {N : ℤ} (hN : v X ≤ v t ^ N) : N ≤ secondaryOrder (w X) := by
  rw [(hT X hX).1]; exact (valuation_le_zpow_iff_le_order2 hWitness ht hNonneg7 N).mp hN

theorem four_coord_monomial_mem_bounded (u : Fin 4 → F) (hu : ∀ i, u i ∈ L) (u0 : ∀ i, u i ≠ 0) {M : F} (hM : M ∈ L)
    (M0 : M ≠ 0)
    (k : ℕ) (hk : k ≤ 8) :
    u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) * u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-(k : ℤ))
      ∈ boundedLaurentProducts 400 L := by
  have s := fun i (n : ℤ) => zpow_mem_bounded_products (hu i) (N := n.natAbs) n (by simp)
  have z := fun i (n : ℤ) => zpow_ne_zero n (u0 i)
  have h := mul_mem_bounded_products_add (mul_mem_bounded_products_add (mul_mem_bounded_products_add
      (mul_mem_bounded_products_add (mul_mem_bounded_products_add (s 0 2) (s 1 2) (z 0 2) (z 1 2))
      (s 2 2)
    (by simp [u0]) (z 2 2)) (s 3 2) (by simp [u0]) (z 3 2))
    (zpow_mem_bounded_products hM (N := 7) 7 (by norm_num)) (by simp [u0]) (zpow_ne_zero _ M0)) (s 0 (-(k : ℤ)))
    (by simp [u0, M0]) (z 0 _)
  exact bounded_products_mono4 (by simp; omega) h

theorem seven_dvd_all_diffs_of_base (m : Fin 4 → ℤ) (h1 : 7 ∣ m 1 - m 0) (h2 : 7 ∣ m 2 - m 0) (h3 : 7 ∣ m 3 - m 0) :
    ∀ i j, 7 ∣ m i - m j := by
  have h : ∀ i, 7 ∣ m i - m 0 := by
    intro i; fin_cases i
    · simp
    · exact h1
    · exact h2
    · exact h3
  intro i j
  have := dvd_sub (h i) (h j)
  rwa [sub_sub_sub_cancel_right] at this

theorem exists_min_with_seven_gap_four (m : Fin 4 → ℤ) (h : ∃ j, ∀ i, m i = m j ∨ m j + 7 ≤ m i) :
    ∃ combinedGeneratorSystem, (m 0 = combinedGeneratorSystem ∨ combinedGeneratorSystem + 7 ≤ m 0) ∧ (m 1 =
        combinedGeneratorSystem ∨ combinedGeneratorSystem + 7 ≤ m 1) ∧ (m 2 = combinedGeneratorSystem ∨
        combinedGeneratorSystem + 7 ≤ m 2) ∧
      (m 3 = combinedGeneratorSystem ∨ combinedGeneratorSystem + 7 ≤ m 3) ∧ (m 0 = combinedGeneratorSystem ∨
          m 1 = combinedGeneratorSystem ∨ m 2 = combinedGeneratorSystem ∨ m 3 = combinedGeneratorSystem) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨m j, hj 0, hj 1, hj 2, hj 3, ?_⟩
  fin_cases j <;> simp

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem valuation_order_neg_div (hWitness : ∀ g, size2 (v g) = 0) (ht : secondaryOrder (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    secondaryOrder (v (-x / y)) = secondaryOrder (v x) - secondaryOrder (v y) := by
  rw [neg_div, Valuation.map_neg, valuation_order_div3 hWitness ht hx hy]

theorem log_deriv_div_bound_by_order_eq (e : DiscreteValuationBounds D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (logDeriv2 D (x / y)) ≤ v t ^ (-(if secondaryOrder (v x) = secondaryOrder (v y) then 0 else 1 : ℤ)) := by
  apply log_deriv_le_uniformizer_neg_pow e (div_ne_zero hx hy)
  split_ifs with h
  · right; rw [valuation_order_div3 e.exp_factorization_near_one e.ht hx hy]; omega
  · left; rfl

theorem log_deriv_neg_div_bound_by_order_eq (e : DiscreteValuationBounds D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (logDeriv2 D (-x / y)) ≤ v t ^ (-(if secondaryOrder (v x) = secondaryOrder (v y) then 0 else 1 : ℤ)) := by
  have : logDeriv2 D (-x / y) = logDeriv2 D (x / y) := by
    unfold logDeriv2; rw [neg_div, map_neg, neg_div_neg_eq]
  rw [this]; exact log_deriv_div_bound_by_order_eq e hx hy

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem order_gap_bound_of_zero_maximal (e : DiscreteValuationBounds D δ q v t) (hT : ∀ g ∈ boundedLaurentProducts 400 L,
    secondaryOrder (w g) = secondaryOrder (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L) (hM : auxiliaryExpression D δ q u ∈ L)
    (hmax : w (u 0) = n746359 w u)
    (hApprox : ∃ j, ∀ i, secondaryOrder (v (u i)) = secondaryOrder (v (u j)) ∨ secondaryOrder (v (u j)) + 7 ≤ secondaryOrder (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ secondaryOrder (w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0)) ∧
    (secondaryOrder (w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ secondaryOrder (v (u i)) - secondaryOrder (v (u j))) := by
  have hWitness := e.exp_factorization_near_one; have ht := e.ht
  have hMBound : auxiliaryExpression D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * auxiliaryExpression D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * auxiliaryExpression D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (auxiliaryExpression D δ q u / u 0) ^ 7 / u 0 ∈ boundedLaurentProducts 400 L := by
    rw [h1]; exact four_coord_monomial_mem_bounded u hL hNonzero hM hMBound 8 (by norm_num)
  have hMin2 : ∀ j, secondaryOrder (v (u 0)) ≤ secondaryOrder (v (u j)) := fun j =>
    order_le_of_comparison_valuation_le hWitness ht hT (hL j) (hL 0) (hNonzero j) (hNonzero 0)
      (hmax ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨combinedGeneratorSystem, a0, a1, a2, a3, A_comp_add⟩ := exists_min_with_seven_gap_four (fun i =>
      secondaryOrder (v (u i))) hApprox
  have m1 := hMin2 1; have rho_inv_mul_rho := hMin2 2; have hBound2_2 := hMin2 3
  set n : ℤ := if secondaryOrder (v (u 1)) = secondaryOrder (v (u 3)) ∧ secondaryOrder (v (u 2)) =
      secondaryOrder (v (u 3)) then 0 else 1 with hn
  have hn' : (n = 0 ∧ secondaryOrder (v (u 1)) = secondaryOrder (v (u 3)) ∧ secondaryOrder (v (u 2)) =
      secondaryOrder (v (u 3))) ∨ n = 1 := by
    rw [hn]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (auxiliaryExpression D δ q u) ≤ v t ^ (-n + -n) := by
    unfold auxiliaryExpression
    refine triple_form_le_uniformizer_neg_twice e (div_ne_zero (neg_ne_zero.mpr (hNonzero 1)) (hNonzero 3))
      (div_ne_zero (neg_ne_zero.mpr (hNonzero 2)) (hNonzero 3))
      (valuation_le_zpow_of_exponent_le ht hWitness (log_deriv_neg_div_bound_by_order_eq e (hNonzero 1)
          (hNonzero 3)) ?_) (valuation_le_zpow_of_exponent_le ht hWitness (log_deriv_neg_div_bound_by_order_eq e
          (hNonzero 2) (hNonzero 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hb := valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness
      (valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness
      (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 0)) 2)
    (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 1)) 2))
        (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 2)) 2))
    (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 3)) 2))
        (valuation_pow_le_zpow_mul ht hWitness hf 7)) (valuation_pow_le_zpow_mul ht hWitness
        (val_inv_le_uniformizer_neg_order ht hWitness (hNonzero 0)) 8)
  rw [← h2] at hb
  have hfin := le_order_of_valuation_le_zpow hWitness ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => seven_dvd_all_diffs_of_base (fun i => secondaryOrder (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem order_gap_bound_of_last_pair_maximal (e : DiscreteValuationBounds D δ q v t) (hT :
    ∀ g ∈ boundedLaurentProducts 400 L, secondaryOrder (w g) = secondaryOrder (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L)
    (hM : u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2 ∈ L)
    (hMaxBound8 : w (u 2) = n746359 w u) (hLeft7 : w (u 3) = n746359 w u)
    (hApprox : ∃ j, ∀ i, secondaryOrder (v (u i)) = secondaryOrder (v (u j)) ∨ secondaryOrder (v (u j)) + 7 ≤ secondaryOrder (v (u i)))
    (hX : (∏ i, u i) ^ 2 *
      (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D
          (u 1 / u 3) * sumLogDerivRatios D u / u 2) ^ 7 / u 0 ≠ 0) :
    0 ≤ secondaryOrder (w ((∏ i, u i) ^ 2 *
      (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D
          (u 1 / u 3) * sumLogDerivRatios D u / u 2) ^ 7 / u 0)) ∧
    (secondaryOrder (w ((∏ i, u i) ^ 2 *
      (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D
          (u 1 / u 3) * sumLogDerivRatios D u / u 2) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ secondaryOrder (v (u i)) - secondaryOrder (v (u j))) := by
  have hWitness := e.exp_factorization_near_one; have ht := e.ht
  set M := u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D
      (u 1 / u 3) * sumLogDerivRatios D u / u 2 with hMDef
  have hMBound : M ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-((1 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * M ^ 7 * (u 0)⁻¹ ^ 1 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * M ^ 7 / u 0 ∈ boundedLaurentProducts 400 L := by
    rw [h1]; exact four_coord_monomial_mem_bounded u hL hNonzero hM hMBound 1 (by norm_num)
  have hMin2 : ∀ j, secondaryOrder (v (u 2)) ≤ secondaryOrder (v (u j)) := fun j =>
    order_le_of_comparison_valuation_le hWitness ht hT (hL j) (hL 2) (hNonzero j) (hNonzero 2)
      (hMaxBound8 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  have hMinAlong : ∀ j, secondaryOrder (v (u 3)) ≤ secondaryOrder (v (u j)) := fun j =>
    order_le_of_comparison_valuation_le hWitness ht hT (hL j) (hL 3) (hNonzero j) (hNonzero 3)
      (hLeft7 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨combinedGeneratorSystem, a0, a1, a2, a3, A_comp_add⟩ := exists_min_with_seven_gap_four (fun i =>
      secondaryOrder (v (u i))) hApprox
  have m0 := hMin2 0; have m1 := hMin2 1; have hBound2_2 := hMin2 3; have rho_inv_mul_rho := hMinAlong 2
  have hSwap : auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) = quadraticSymbol D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp [auxiliaryExpression, Equiv.swap_apply_of_ne_of_ne]
  set n1 : ℤ := if secondaryOrder (v (u 1)) = secondaryOrder (v (u 3)) ∧ secondaryOrder (v (u 0)) =
      secondaryOrder (v (u 3)) then 0 else 1 with hn1
  have hOneLeN2 : (n1 = 0 ∧ secondaryOrder (v (u 1)) = secondaryOrder (v (u 3)) ∧ secondaryOrder (v (u 0)) =
      secondaryOrder (v (u 3))) ∨ n1 = 1 := by
    rw [hn1]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set hFirstBound4 : ℤ := if secondaryOrder (v (u 1)) = secondaryOrder (v (u 3)) then 0 else 1 with hn2
  have hIndexBound18 : (hFirstBound4 = 0 ∧ secondaryOrder (v (u 1)) = secondaryOrder (v (u 3))) ∨ hFirstBound4 = 1 := by
    rw [hn2]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set sampleDegrees : ℤ := if secondaryOrder (v (u 0)) = secondaryOrder (v (u 1)) then 0 else 1 with hn3
  have hFirstPairCases : (sampleDegrees = 0 ∧ secondaryOrder (v (u 0)) = secondaryOrder (v (u 1))) ∨ sampleDegrees = 1 := by
    rw [hn3]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2)) ≤ v t ^ (-n1 + -n1) := by
    rw [hSwap]
    refine triple_form_le_uniformizer_neg_twice e (div_ne_zero (neg_ne_zero.mpr (hNonzero 1)) (hNonzero 3))
      (div_ne_zero (neg_ne_zero.mpr (hNonzero 0)) (hNonzero 3))
      (valuation_le_zpow_of_exponent_le ht hWitness (log_deriv_neg_div_bound_by_order_eq e (hNonzero 1)
          (hNonzero 3)) ?_) (valuation_le_zpow_of_exponent_le ht hWitness (log_deriv_neg_div_bound_by_order_eq e
          (hNonzero 0) (hNonzero 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hT1 : v (u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ≤
      v t ^ (secondaryOrder (v (u 0)) + (-n1 + -n1) + 2 * -secondaryOrder (v (u 2))) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness
        (val_le_uniformizer_pow_order ht hWitness (hNonzero 0)) hf) (valuation_pow_le_zpow_mul ht hWitness
        (val_inv_le_uniformizer_neg_order ht hWitness (hNonzero 2)) 2)
  have hZeroOff : v (sumLogDerivRatios D u) ≤ v t ^ (-sampleDegrees) := by
    unfold sumLogDerivRatios
    refine valuation_add_le_zpow ht hWitness (log_deriv_div_bound_by_order_eq e (hNonzero 0) (hNonzero 1))
        (log_deriv_div_bound_by_order_eq e (hNonzero 2) (hNonzero 3)) le_rfl ?_
    split_ifs <;> omega
  have hUpperBound : v (logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2) ≤ v t ^ (-hFirstBound4 +
      -sampleDegrees + -secondaryOrder (v (u 2))) := by
    rw [div_eq_mul_inv]
    exact valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness (log_deriv_div_bound_by_order_eq e
        (hNonzero 1) (hNonzero 3)) hZeroOff) (val_inv_le_uniformizer_neg_order ht hWitness (hNonzero 2))
  have hE := valuation_add_le_zpow ht hWitness hT1 hUpperBound (min_le_left _ _) (min_le_right _ _)
  rw [← hMDef] at hE
  have hb := valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness
      (valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness
      (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 0)) 2)
    (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 1)) 2))
        (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 2)) 2))
    (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 3)) 2))
        (valuation_pow_le_zpow_mul ht hWitness hE 7)) (valuation_pow_le_zpow_mul ht hWitness
        (val_inv_le_uniformizer_neg_order ht hWitness (hNonzero 0)) 1)
  rw [← h2] at hb
  have hfin := le_order_of_valuation_le_zpow hWitness ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => seven_dvd_all_diffs_of_base (fun i => secondaryOrder (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem order_gap_bound_of_pair_sum (e : DiscreteValuationBounds D δ q v t) (hT : ∀ g ∈ boundedLaurentProducts 400 L,
    secondaryOrder (w g) = secondaryOrder (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0) (hPair2 : u 0 + u 1 ≠ 0)
        (hL : ∀ i, u i ∈ L)
    (hDimEq01 : u 0 + u 1 ∈ L) (hM : hAConditions D δ q u ∈ L) (hN : LocalConfiguration D w u)
    (hApprox : ∃ j, ∀ i, secondaryOrder (v (u i)) = secondaryOrder (v (u j)) ∨ secondaryOrder (v (u j)) + 7 ≤ secondaryOrder (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (hAConditions D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ secondaryOrder (w ((∏ i, u i) ^ 2 * (hAConditions D δ q u / u 0) ^ 7 / u 0)) ∧
    (secondaryOrder (w ((∏ i, u i) ^ 2 * (hAConditions D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ secondaryOrder (v (u i)) - secondaryOrder (v (u j))) := by
  have hWitness := e.exp_factorization_near_one; have ht := e.ht
  obtain ⟨-, hn1, hn3⟩ := hN
  have hMBound : hAConditions D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (hAConditions D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * hAConditions D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (hAConditions D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * hAConditions D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (hAConditions D δ q u / u 0) ^ 7 / u 0 ∈ boundedLaurentProducts 400 L := by
    rw [h1]; exact four_coord_monomial_mem_bounded u hL hNonzero hM hMBound 8 (by norm_num)
  obtain ⟨combinedGeneratorSystem, a0, a1, a2, a3, A_comp_add⟩ := exists_min_with_seven_gap_four (fun i =>
      secondaryOrder (v (u i))) hApprox
  rw [Fin.sum_univ_four] at hsum
  have hw01 : w (u 0) = w (u 1) := by
    have := w.map_sub_eq_of_lt_right hn1
    rwa [add_sub_cancel_right] at this
  have hValEq23_2 : w (u 2) = w (u 3) := by
    have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have : w (u 2 + u 3) < w (u 3) := by rw [h23, Valuation.map_neg]; exact hn3
    have := w.map_sub_eq_of_lt_right this
    rwa [add_sub_cancel_right] at this
  have hEntry01 := order_eq_of_comparison_valuation_eq hT (hL 0) (hL 1) hw01
  have hPP23Eq := order_eq_of_comparison_valuation_eq hT (hL 2) (hL 3) hValEq23_2
  have s1 := order_le_of_comparison_valuation_le hWitness ht hT hDimEq01 (hL 1) hPair2 (hNonzero 1) hn1.le
  have hSumEstimate3 := order_le_of_comparison_valuation_le hWitness ht hT hDimEq01 (hL 3) hPair2 (hNonzero 3) hn3.le
  set s := secondaryOrder (v (u 0 + u 1))
  set hUControl : ℤ := if secondaryOrder (v (u 1)) = secondaryOrder (v (u 3)) then 0 else 1 with hOpenNoetherian
  have hSecondPairCases : (hUControl = 0 ∧ secondaryOrder (v (u 1)) = secondaryOrder (v (u 3))) ∨ hUControl = 1 := by
    rw [hOpenNoetherian]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set nb : ℤ := if s = secondaryOrder (v (u 3)) then 0 else 1 with hnb
  set hSplit : ℤ := if secondaryOrder (v (u 1)) = secondaryOrder (v (u 3)) ∧ s = secondaryOrder (v (u 3)) then 0 else 1 with hNormBound2
  have hPartitionNormBound : (hSplit = 0 ∧ secondaryOrder (v (u 1)) = secondaryOrder (v (u 3)) ∧
      s = secondaryOrder (v (u 3))) ∨ hSplit = 1 := by
    rw [hNormBound2]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hNonneg6 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hPair2 (hNonzero 3)
  have hU3 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hNonzero 1)) (hNonzero 3)
  have hvb : v ((u 0 + u 1) / u 3) ≤ v t ^ (s - secondaryOrder (v (u 3))) := by
    have := val_le_uniformizer_pow_order ht hWitness hNonneg6; rwa [valuation_order_div3 hWitness ht hPair2 (hNonzero 3)] at this
  have hLogDerivRatio : v (logDeriv2 D (-u 1 / u 3)) ≤ v t ^ (-hUControl) :=
      log_deriv_neg_div_bound_by_order_eq e (hNonzero 1) (hNonzero 3)
  have hBlockTransform : v (logDeriv2 D ((u 0 + u 1) / u 3)) ≤ v t ^ (-nb) := log_deriv_div_bound_by_order_eq e hPair2 (hNonzero 3)
  have hf : v (quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ v t ^ (-hSplit + -hSplit) := by
    refine triple_form_le_uniformizer_neg_twice e hU3 hNonneg6 (valuation_le_zpow_of_exponent_le ht hWitness
        hLogDerivRatio ?_) (valuation_le_zpow_of_exponent_le ht hWitness hBlockTransform ?_)
    · simp only [hNormBound2, hOpenNoetherian]; split_ifs <;> omega
    · simp only [hNormBound2, hnb]; split_ifs <;> omega
  have hnum := valuation_add_le_zpow ht hWitness (valuation_mul_le_zpow_add ht hWitness (valuation_pow_le_zpow_mul ht hWitness hvb 2) hf)
    (valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness hvb hLogDerivRatio)
        (valuation_sub_le_zpow ht hWitness hBlockTransform hLogDerivRatio (c := -hSplit)
             (by simp only [hNormBound2, hnb]; split_ifs <;> omega)
      (by simp only [hNormBound2, hOpenNoetherian]; split_ifs <;> omega))) (min_le_left _ _) (min_le_right _ _)
  have h1b : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [eq_div_iff (hNonzero 3), add_mul, div_mul_cancel₀ _ (hNonzero 3)]; linear_combination hsum
  have hSumRatioUnit : v (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [h1b, valuation_eq_zpow_order hWitness ht (div_ne_zero (neg_ne_zero.mpr (hNonzero 2)) (hNonzero 3)),
      valuation_order_neg_div hWitness ht (hNonzero 2) (hNonzero 3), hPP23Eq, sub_self, zpow_zero]
  have hA : v (hAConditions D δ q u) ≤ v t ^ (min (2 * (s - secondaryOrder (v (u 3))) + (-hSplit + -hSplit))
      (s - secondaryOrder (v (u 3)) + -hUControl + -hSplit)) := by
    unfold hAConditions
    simp only
    rw [map_div₀, map_pow, hSumRatioUnit, one_pow, div_one]
    push_cast at hnum
    exact hnum
  have hb := valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness
      (valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness (valuation_mul_le_zpow_add ht hWitness
      (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 0)) 2)
    (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 1)) 2))
        (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 2)) 2))
    (valuation_pow_le_zpow_mul ht hWitness (val_le_uniformizer_pow_order ht hWitness (hNonzero 3)) 2))
        (valuation_pow_le_zpow_mul ht hWitness hA 7)) (valuation_pow_le_zpow_mul ht hWitness
        (val_inv_le_uniformizer_neg_order ht hWitness (hNonzero 0)) 8)
  rw [← h2] at hb
  have hfin := le_order_of_valuation_le_zpow hWitness ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => seven_dvd_all_diffs_of_base (fun i => secondaryOrder (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

end nonneg_order_and_seven_dvd_of_eq

theorem nonneg_order_and_seven_dvd_of_eq : AuxiliaryOrderAndSevenDivisibility := by
  intro K F _ _ _ _ _ D u hCompat6 S q0 q hB hF0 hF hApprox d k hkCond hNormV
  obtain ⟨v, hPl, ⟨t, ht⟩, hD, hDeltaBound9, hTRpow⟩ := hkCond
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have e : nonneg_order_and_seven_dvd_of_eq.DiscreteValuationBounds D (S.δ d) (q d) v t :=
    { exp_factorization_near_one := hPl.1, ht := ht, hD := hD, hδ := fun g => (hDeltaBound9 g).1, hq := fun g => (hDeltaBound9 g).2,
      two := by
        rw [nonneg_order_and_seven_dvd_of_eq.valuation_eq_zpow_order hPl.1 ht h2]
        have := hPl.2 2
        rw [map_ofNat] at this
        rw [this, zpow_zero] }
  set L := comparisonList D (S.δ d) u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => auxiliaryComparisonValues D (S.δ d) (q d) (u ∘ σ) with hLDef
  have hT : ∀ g ∈ boundedLaurentProducts 400 L, secondaryOrder (S.w d g) = secondaryOrder (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1) := hTRpow
  have hNondegL2 : ∀ i, u i ∈ L := by
    intro i
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have hL2 : ∀ i j, u i + u j ∈ L := by
    intro i j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
  have hCubeLower : ∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ auxiliaryComparisonValues D (S.δ d) (q d) (u ∘ σ), x ∈ L := by
    intro σ x hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨σ, by simp, hx⟩)
  have hPlaceApprox := hApprox v hPl ⟨t, ht⟩
  obtain ⟨hFirstCond, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v
      (u i))
  have hCoordRelation4 : ∀ i, secondaryOrder (v (u i)) = secondaryOrder (v (u hFirstCond)) ∨
      secondaryOrder (v (u hFirstCond)) + 7 ≤ secondaryOrder (v (u i)) := by
    intro i; have := hPlaceApprox i; simp only [normalizedCoordOrder, n746359, hj1] at this; omega
  obtain ⟨hInvJNonneg, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w d
      (u i))
  unfold to_absolute_value_apply at hNormV ⊢
  split_ifs at hNormV ⊢ with hc
  · obtain ⟨-, hIs⟩ := hc.choose_spec
    set σ := hc.choose.1
    set E := hc.choose.2
    have hne' : ∀ i, (u ∘ σ) i ≠ 0 := fun i => hCompat6.ne _
    have hL' : ∀ i, (u ∘ σ) i ∈ L := fun i => hNondegL2 _
    have hsum' : ∑ i, (u ∘ σ) i = 0 := (Equiv.sum_comp σ u).trans hCompat6.eq
    have hValRatio : (u ∘ σ) 0 + (u ∘ σ) 1 ≠ 0 := hCompat6.off _ _ (σ.injective.ne (by decide))
    have hPermutedGap : ∃ j, ∀ i, secondaryOrder (v ((u ∘ σ) i)) = secondaryOrder (v ((u ∘ σ) j)) ∨
        secondaryOrder (v ((u ∘ σ) j)) + 7 ≤ secondaryOrder (v ((u ∘ σ) i)) :=
      ⟨σ.symm hFirstCond, fun i => by simp only [Function.comp, Equiv.apply_symm_apply]; exact hCoordRelation4 (σ i)⟩
    have hX : (∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0 ≠ 0 := by
      intro h; apply hNormV; simp only [nu2]; rw [h]; simp
    have key : 0 ≤ secondaryOrder (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) ∧
        (secondaryOrder (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) = 0 →
          ∀ i j, 7 ∣ secondaryOrder (v ((u ∘ σ) i)) - secondaryOrder (v ((u ∘ σ) j))) := by
      rcases hIs with ⟨hN, hE⟩ | ⟨-, ⟨hmax, hE⟩ | ⟨-, hHalfBound, hCubeLe, hE⟩⟩
      · rw [hE] at hX ⊢
        exact nonneg_order_and_seven_dvd_of_eq.order_gap_bound_of_pair_sum e hT _ hne' hsum' hValRatio hL' (hL2 _ _) (hCubeLower σ _
            (by simp [auxiliaryComparisonValues])) hN hPermutedGap hX
      · rw [hE] at hX ⊢
        exact nonneg_order_and_seven_dvd_of_eq.order_gap_bound_of_zero_maximal e hT _ hne' hL' (hCubeLower σ _
            (by simp [auxiliaryComparisonValues])) hmax hPermutedGap hX
      · rw [hE] at hX ⊢
        exact nonneg_order_and_seven_dvd_of_eq.order_gap_bound_of_last_pair_maximal e hT _ hne' hL' (hCubeLower σ _
            (by simp [auxiliaryComparisonValues])) hHalfBound hCubeLe hPermutedGap hX
    have hUnit : secondaryOrder (nu2 (S.w d) (u ∘ σ) E) =
        7 * secondaryOrder (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) := by
      unfold nu2; rw [nonneg_order_and_seven_dvd_of_eq.valuation_order_pow18]; push_cast; ring
    rw [hUnit]
    refine ⟨by omega, fun h0 i => ?_⟩
    have := key.2 (by omega) (σ.symm i) (σ.symm hInvJNonneg)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    unfold normalizedCoordOrder n746359
    rw [hj0, (hT _ (nonneg_order_and_seven_dvd_of_eq.mem_bounded_products_of_mem3 (hNondegL2 i))).1,
        (hT _ (nonneg_order_and_seven_dvd_of_eq.mem_bounded_products_of_mem3 (hNondegL2 hInvJNonneg))).1]
    exact this
  · exact absurd rfl hNormV

end ArithmeticCore.DiophantineExamples
