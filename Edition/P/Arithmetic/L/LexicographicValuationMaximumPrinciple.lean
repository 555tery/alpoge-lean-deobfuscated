/- Reading edition
Develops arithmetic for lexicographic valuation coordinates and uses edge variation to
extend degree bounds at Gauss vertices to interpolation bounds throughout a complex.
-/

import P.Arithmetic.G.GaussVertexFrameConstruction

noncomputable section
namespace ArithmeticCore.GaussNorm.ComplexDegreeBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm
    ArithmeticCore.GaussNorm.AlgebraicOrbits

def lexValue (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
theorem lex_value_mul (x y : ℝ) (k j : ℤ) : lexValue x k * lexValue y j = lexValue (x + y) (k + j) := by
  unfold lexValue; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem lex_value_inv (x : ℝ) (k : ℤ) : (lexValue x k)⁻¹ = lexValue (-x) (-k) := by
  unfold lexValue; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem dim_lex_value (x : ℝ) (k : ℤ) : size2 (lexValue x k) = x := by simp [size2, lexValue]
theorem valuation_order_lex_value (x : ℝ) (k : ℤ) : secondaryOrder (lexValue x k) = -k := by simp [secondaryOrder, lexValue]
theorem exists_lex_value_of_ne_zero (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = lexValue x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [lexValue]⟩
theorem one_eq_lex_value : (1 : Γ) = lexValue 0 0 := rfl
theorem dim_one15 : size2 (1 : Γ) = 0 := by rw [one_eq_lex_value, dim_lex_value]
theorem valuation_order_one5 : secondaryOrder (1 : Γ) = 0 := by rw [one_eq_lex_value, valuation_order_lex_value]; rfl
theorem dim_mul20 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, k, rfl⟩ := exists_lex_value_of_ne_zero a ha; obtain ⟨y, j, rfl⟩ := exists_lex_value_of_ne_zero b hb
  rw [lex_value_mul, dim_lex_value, dim_lex_value, dim_lex_value]
theorem valuation_order_mul24 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, k, rfl⟩ := exists_lex_value_of_ne_zero a ha; obtain ⟨y, j, rfl⟩ := exists_lex_value_of_ne_zero b hb
  rw [lex_value_mul, valuation_order_lex_value, valuation_order_lex_value, valuation_order_lex_value]; ring
theorem dim_inv {a : Γ} (ha : a ≠ 0) : size2 a⁻¹ = -size2 a := by
  obtain ⟨x, k, rfl⟩ := exists_lex_value_of_ne_zero a ha; rw [lex_value_inv, dim_lex_value, dim_lex_value]
theorem valuation_order_inv2 {a : Γ} (ha : a ≠ 0) : secondaryOrder a⁻¹ = -secondaryOrder a := by
  obtain ⟨x, k, rfl⟩ := exists_lex_value_of_ne_zero a ha; rw [lex_value_inv, valuation_order_lex_value, valuation_order_lex_value]
theorem dim_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one15]
  | succ n ih => rw [pow_succ, dim_mul20 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem valuation_order_pow14 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [valuation_order_one5]
  | succ n ih => rw [pow_succ, valuation_order_mul24 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem eq_of_dim_and_order_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : size2 a = size2 b) (h2 : secondaryOrder a =
    secondaryOrder b) : a = b :=
  le_antisymm ((le_iff_dim_lt_or_eq_and_order_ge2 ha hb).2 (Or.inr ⟨h1,
      h2.ge⟩)) ((le_iff_dim_lt_or_eq_and_order_ge2 hb ha).2 (Or.inr ⟨h1.symm, h2.le⟩))
theorem dim_nonpos_of_le_one {a : Γ} (ha : a ≠ 0) (h : a ≤ 1) : size2 a ≤ 0 := by
  rcases (le_iff_dim_lt_or_eq_and_order_ge2 ha one_ne_zero).1 h with h | ⟨h, -⟩
  · rw [dim_one15] at h; exact h.le
  · rw [dim_one15] at h; exact h.le
theorem lt_one_of_dim_neg9 {a : Γ} (ha : a ≠ 0) (h : size2 a < 0) : a < 1 :=
  lt_of_le_of_ne ((le_iff_dim_lt_or_eq_and_order_ge2 ha one_ne_zero).2 (Or.inl (by rwa [dim_one15])))
    fun e => by rw [e, dim_one15] at h; exact lt_irrefl _ h
theorem one_lt_of_dim_pos {a : Γ} (ha : a ≠ 0) (h : 0 < size2 a) : 1 < a :=
  lt_of_le_of_ne ((le_iff_dim_lt_or_eq_and_order_ge2 one_ne_zero ha).2 (Or.inl (by rwa [dim_one15])))
    fun e => by rw [← e, dim_one15] at h; exact lt_irrefl _ h
theorem le_one_of_dim_nonpos_of_order_nonneg {a : Γ} (ha : a ≠ 0) (h1 : size2 a ≤ 0) (h2 : 0 ≤ secondaryOrder a) : a ≤ 1 := by
  refine (le_iff_dim_lt_or_eq_and_order_ge2 ha one_ne_zero).2 ?_
  rcases h1.lt_or_eq with h | h
  · exact Or.inl (by rwa [dim_one15])
  · exact Or.inr ⟨by rw [h, dim_one15], by rw [valuation_order_one5]; exact h2⟩
theorem order_nonneg_of_dim_zero_le_one {a : Γ} (ha : a ≠ 0) (h0 : size2 a = 0) (h : a ≤ 1) : 0 ≤ secondaryOrder a := by
  rcases (le_iff_dim_lt_or_eq_and_order_ge2 ha one_ne_zero).1 h with h | ⟨-, h⟩
  · rw [dim_one15, h0] at h; exact absurd h (lt_irrefl _)
  · rwa [valuation_order_one5] at h
theorem one_le_of_dim_zero_order_nonpos {a : Γ} (ha : a ≠ 0) (h0 : size2 a = 0) (h : secondaryOrder a ≤ 0) : 1 ≤ a :=
  (le_iff_dim_lt_or_eq_and_order_ge2 one_ne_zero ha).2 (Or.inr ⟨by rw [dim_one15, h0], by rwa [valuation_order_one5]⟩)

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem gauss_value_parameter {t : F} {w : Valuation F Γ} (hw : w ∈ gaussValuations K t) : w t = 1 := by
  simpa using hw.2 Polynomial.X

def adjustedDim (S : DirectionalValuationSystem 2 K F D) (g t : F) (k : ℕ) : ℝ :=
    size2 (S.projectedUnitValuation g) - k * max 0 (size2 (S.projectedUnitValuation t))
def adjustedOrder (S : DirectionalValuationSystem 2 K F D) (g t : F) (k : ℕ) (d : S.Dir) : ℤ :=
  secondaryOrder (S.w d g) - k * (if 0 < size2 (S.projectedUnitValuation t) then secondaryOrder (S.w d t) else 0)

theorem flat (S : DirectionalValuationSystem 2 K F D) {t : F} (ht : t ≠ 0) (hns : ¬ (S.projectedUnitValuation t = 1 ∧
    ∀ c : K, ¬ S.projectedUnitValuation (t - ι c) < 1))
    (h0 : size2 (S.projectedUnitValuation t) = 0) (d : S.Dir) : S.w d t = 1 := by
  have e1 : S.projectedUnitValuation t = 1 := eq_of_dim_and_order_eq ((Valuation.ne_zero_iff _).2 ht) one_ne_zero (by rw [h0, dim_one15])
    (by rw [S.real2, valuation_order_one5])
  push_neg at hns
  obtain ⟨c, hc⟩ := hns e1
  have hc1 : S.projectedUnitValuation (ι c) = 1 := by
    have := S.projectedUnitValuation.map_sub_eq_of_lt_left (x := t) (y := t - ι c) (by rw [e1]; exact hc)
    rwa [sub_sub_cancel, e1] at this
  have c0 : ι c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  have hBasicBound : S.w d (ι c) = 1 := eq_of_dim_and_order_eq ((Valuation.ne_zero_iff _).2 c0) one_ne_zero
    (by rw [S.size, hc1, dim_one15]) (by rw [S.const, valuation_order_one5])
  have := (S.w d).map_add_eq_of_lt_right (x := t - ι c) (y := ι c) (by rw [hBasicBound]; exact dir_lt_one_of_base_lt_one (S := S) d hc)
  rwa [sub_add_cancel, hBasicBound] at this

variable {base : Set F} {pairing_radical_bound : (F → F) → Set F}

theorem edge_interp_eq_sub_movement (C : Complex 2 K F D base pairing_radical_bound) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hPos12 : t ≠ 0)
    (hT : g ∈ pairing_radical_bound ((C.S z).δ d) ∧ t ∈ pairing_radical_bound ((C.S z).δ d) ∧ t⁻¹ ∈ pairing_radical_bound ((C.S z).δ d))
    (hFlat3 : size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0) :
    ∃ len : ℝ, 0 < len ∧ adjustedDim (C.S z') g t k = adjustedDim (C.S z) g t k - len * adjustedOrder (C.S z) g t k d := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have intervalProjection2 := (hl t hT.2.1).2.1
  have chartData4 := (hl t⁻¹ hT.2.2).2.2
  simp only [] at eg intervalProjection2 chartData4
  rw [(C.S z').size, (C.S z).size] at eg intervalProjection2
  have t0 : ∀ (S : DirectionalValuationSystem 2 K F D) (d : S.Dir), S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 hPos12
  refine ⟨len, hlen, ?_⟩
  unfold adjustedDim adjustedOrder
  rcases lt_trichotomy (size2 ((C.S z).projectedUnitValuation t)) 0 with h | h | h
  · have h1 : (C.S z).w d t ≤ 1 := (lt_one_of_dim_neg9 (t0 _ _) (by rw [(C.S z).size]; exact h)).le
    have h2 := dim_nonpos_of_le_one (t0 _ _) ((hl t hT.2.1).2.2.1 h1)
    rw [(C.S z').size] at h2
    rw [max_eq_left h.le, max_eq_left h2, if_neg (not_lt.2 h.le), eg]; push_cast; ring
  · have h2 : size2 ((C.S z').projectedUnitValuation t) = 0 := by rw [intervalProjection2, h, hFlat3 h d]; simp
    rw [h, h2, if_neg (lt_irrefl _), eg]; push_cast;  ring
  · have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (one_lt_of_dim_pos (t0 _ _) (by rw [(C.S z).size]; exact h))).le
    have h2 := dim_nonpos_of_le_one ((Valuation.ne_zero_iff _).2 (inv_ne_zero hPos12)) (chartData4.1 h1)
    rw [map_inv₀, dim_inv (t0 _ _), (C.S z').size] at h2
    rw [max_eq_right h.le, max_eq_right (by linarith), if_pos h, eg, intervalProjection2]; push_cast; ring

theorem movement_zero_at_non_gauss_max (C : Complex 2 K F D base pairing_radical_bound) {z : C.V} {g t : F} (k :
    ℕ) (hg0 : g ≠ 0) (hPos12 : t ≠ 0)
    (hmax : ∀ z', adjustedDim (C.S z') g t k ≤ adjustedDim (C.S z) g t k)
    (hFlat3 : ∀ z : C.V, ¬ isGaussVertex C t z → size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0)
    (hz : ¬ isGaussVertex C t z) (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ pairing_radical_bound δ ∧
        t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ)
    (hgl : g ∈ degreeBounded K t k) : ∀ d, adjustedOrder (C.S z) g t k d = 0 := by
  have hNormSmul : ∀ d, (C.S z).w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hg0
  have ofFunction : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hPos12
  have nonneg : ∀ d, 0 ≤ adjustedOrder (C.S z) g t k d := by
    intro d
    rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨len, hlen, e⟩ := edge_interp_eq_sub_movement C he k hg0 hPos12 (hT _) (hFlat3 z hz)
      have := hmax z'
      rw [e] at this
      have : (0 : ℝ) ≤ adjustedOrder (C.S z) g t k d := by
        by_contra h; push_neg at h; nlinarith
      exact_mod_cast this
    · have mem_family := (hR' g (hR g hb.1).1).2.2
      have hSmul3 := (hR' t (hR t hb.2).1).2.2
      have mulVec_mem := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, valuation_order_inv2 (ofFunction d)] at mulVec_mem
      have : secondaryOrder ((C.S z).w d t) = 0 := by omega
      unfold adjustedOrder; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact mem_family
    · have hP : IsGeometricValuation K u := ⟨hu1, hu2⟩
      have hCoeffZeroNe := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨intervalProjection2, htLower⟩ := hu t (hT _).2.1
      obtain ⟨-, hi1⟩ := hu t⁻¹ (hT _).2.2
      have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
      unfold adjustedOrder; rw [eg]
      rcases lt_trichotomy (size2 ((C.S z).projectedUnitValuation t)) 0 with h | h | h
      · rw [if_neg (not_lt.2 h.le)]
        have := htLower (lt_one_of_dim_neg9 (ofFunction d) (by rw [(C.S z).size]; exact h)).le
        rw [max_eq_left this, one_pow] at hCoeffZeroNe
        simpa using order_nonneg_of_dim_zero_le_one (un g hg0) (hu1 g) hCoeffZeroNe
      · rw [if_neg (by rw [h]; exact lt_irrefl _)]
        have := htLower (le_one_of_dim_nonpos_of_order_nonneg (ofFunction d) (by rw [(C.S z).size, h]) (by rw [hFlat3 z hz h d]))
        rw [max_eq_left this, one_pow] at hCoeffZeroNe
        simpa using order_nonneg_of_dim_zero_le_one (un g hg0) (hu1 g) hCoeffZeroNe
      · rw [if_pos h, intervalProjection2]
        have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
          rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (one_lt_of_dim_pos (ofFunction d) (by rw [(C.S z).size]; exact h))).le
        have := order_nonneg_of_dim_zero_le_one (un _ (inv_ne_zero hPos12)) (hu1 _) (hi1 h1)
        rw [map_inv₀, valuation_order_inv2 (un t hPos12)] at this
        have hOneLe35 : 1 ≤ u t := one_le_of_dim_zero_order_nonpos (un t hPos12) (hu1 t) (by omega)
        rw [max_eq_right hOneLe35] at hCoeffZeroNe
        rcases (le_iff_dim_lt_or_eq_and_order_ge2 (un g hg0) (pow_ne_zero _ (un t hPos12))).1 hCoeffZeroNe with h' | ⟨-, h'⟩
        · rw [hu1, dim_pow (un t hPos12), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rw [valuation_order_pow14 (un t hPos12)] at h'; omega
  have fg := (C.S z).fin g
  have exists_finite_type_of_affine := (C.S z).fin t
  have fin : (Function.support fun d => adjustedOrder (C.S z) g t k d).Finite := by
    refine (fg.union exists_finite_type_of_affine).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [adjustedOrder, h.1, h.2])
  have sum : ∑ᶠ d, adjustedOrder (C.S z) g t k d = 0 := by
    unfold adjustedOrder
    by_cases h : 0 < size2 ((C.S z).projectedUnitValuation t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (exists_finite_type_of_affine.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => secondaryOrder ((C.S z).w d t)) (k : ℤ), (C.S z).sum g, (C.S z).sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact (C.S z).sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

theorem adjusted_dim_nonpos [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base pairing_radical_bound) (core : Core C)
    (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hD : D t ≠ 0) (h1 : (1 : F) ∈ base)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ pairing_radical_bound δ ∧ t ∈ pairing_radical_bound δ ∧
        t⁻¹ ∈ pairing_radical_bound δ) (hgl : g ∈ degreeBounded K t k)
    (hle : ∀ x, isGaussVertex C t x → size2 ((C.S x).projectedUnitValuation g) ≤ 0) : ∀ z, adjustedDim (C.S z) g t k ≤ 0 := by
  have hPos12 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have hFlat3 : ∀ z : C.V, ¬ isGaussVertex C t z → size2 ((C.S z).projectedUnitValuation t) = 0 →
      ∀ d, secondaryOrder ((C.S z).w d t) = 0 :=
    fun z hz h0 d => by
      rw [flat (C.S z) hPos12 (fun ⟨a, b⟩ => hz (mem_centered_of_sub_not_lt_one2 _ (hN z) a b)) h0 d, valuation_order_one5]
  have hV : ∀ x, isGaussVertex C t x → adjustedDim (C.S x) g t k ≤ 0 := fun x hx => by
    unfold adjustedDim; rw [gauss_value_parameter hx, dim_one15, max_self, mul_zero, sub_zero]; exact hle x hx
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => adjustedDim (C.S z) g t k
  suffices adjustedDim (C.S z) g t k ≤ 0 from fun y => (hz y).trans this
  by_contra hpos
  push_neg at hpos
  obtain ⟨x, hx⟩ := exists_gauss_vertex C core hN h1 hb.2 (fun δ => (hT δ).2.1) hD
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      adjustedDim (C.S y) g t k = adjustedDim (C.S z) g t k := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail y y' _ hYY ih =>
      obtain ⟨d, d', he⟩ := hYY
      have ny : ¬ isGaussVertex C t y := fun h => by have := hV y h; linarith
      have hmax : ∀ z', adjustedDim (C.S z') g t k ≤ adjustedDim (C.S y) g t k := fun z' => ih ▸ hz z'
      obtain ⟨len, -, e⟩ := edge_interp_eq_sub_movement C he k hg0 hPos12 (hT _) (hFlat3 y ny)
      rw [e, movement_zero_at_non_gauss_max C k hg0 hPos12 hmax hFlat3 ny hb hT hgl d, ih]; simp
  have := key x (vertex_path_connected C _ _)
  have := hV x hx
  linarith

end ArithmeticCore.GaussNorm.ComplexDegreeBound
