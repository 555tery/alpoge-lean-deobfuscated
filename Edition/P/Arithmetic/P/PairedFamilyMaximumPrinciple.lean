/- Reading edition
Uses directional valuation estimates to propagate maxima to Gauss vertices and rule out
positive maxima for two families satisfying a cancellation bound.
-/

import P.Arithmetic.L.LexicographicValuationMaximumPrinciple

noncomputable section
namespace ArithmeticCore.GaussNorm.consequencesOfThetaComparison
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm
    ArithmeticCore.GaussNorm.AlgebraicOrbits ArithmeticCore.GaussNorm.ComplexDegreeBound

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem dim_le_of_le18 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  rcases (le_iff_dim_lt_or_eq_and_order_ge2 ha hb).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem lt_of_zero_or_dim_lt {a b : Γ} (ha : a ≠ 0) (h : b = 0 ∨ size2 b < size2 a) : b < a := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.2 ha
  · by_cases hb : b = 0
    · rw [hb]; exact zero_lt_iff.2 ha
    exact lt_of_le_of_ne ((le_iff_dim_lt_or_eq_and_order_ge2 hb ha).2 (Or.inl h)) fun e => by rw [e] at h; exact lt_irrefl _ h

theorem valuations_add_eq_of_dim_lt (S : DirectionalValuationSystem 2 K F D) {g h : F} (hg : g ≠ 0) (hh :
    S.projectedUnitValuation h = 0 ∨ size2 (S.projectedUnitValuation h) < size2 (S.projectedUnitValuation g)) :
    S.projectedUnitValuation (g + h) = S.projectedUnitValuation g ∧ ∀ d, S.w d (g + h) = S.w d g := by
  have l := lt_of_zero_or_dim_lt ((Valuation.ne_zero_iff _).2 hg) hh
  exact ⟨S.projectedUnitValuation.map_add_eq_of_lt_left l, fun d => (S.w d).map_add_eq_of_lt_left (dir_lt_of_base_lt2 (S := S) d l)⟩

variable {base : Set F} {pairing_radical_bound : (F → F) → Set F}

theorem edge_interp_of_dim_eq_zero (C : Complex 2 K F D base pairing_radical_bound) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hPos12 : t ≠ 0)
    (hT : g ∈ pairing_radical_bound ((C.S z).δ d) ∧ t ∈ pairing_radical_bound ((C.S z).δ d)) (h0 :
        size2 ((C.S z).projectedUnitValuation t) = 0) :
    ∃ len : ℝ, 0 < len ∧ adjustedDim (C.S z') g t k =
      adjustedDim (C.S z) g t k - len * (secondaryOrder ((C.S z).w d g) - k * min 0 (secondaryOrder ((C.S z).w d t)) : ℤ) := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have intervalProjection2 := (hl t hT.2).2.1
  rw [(C.S z').size, (C.S z).size] at eg intervalProjection2
  refine ⟨len, hlen, ?_⟩
  unfold adjustedDim
  rw [eg, intervalProjection2, h0, max_self]
  rcases le_total 0 (secondaryOrder ((C.S z).w d t)) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [show (0 : ℝ) ≤ secondaryOrder ((C.S z).w d t) by exact_mod_cast h])]
    push_cast; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith [show (secondaryOrder ((C.S z).w d t) : ℝ) ≤ 0 by exact_mod_cast h])]
    push_cast; ring

theorem movement_nonneg_of_edge_max (C : Complex 2 K F D base pairing_radical_bound) {z : C.V} (d : (C.S z).Dir)
    {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (hPos12 : t ≠ 0) (htBound5 : t ∈ base) (hT : g ∈ pairing_radical_bound ((C.S z).δ d) ∧
        t ∈ pairing_radical_bound ((C.S z).δ d) ∧ t⁻¹ ∈ pairing_radical_bound ((C.S z).δ d))
    (hFlat3 : size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → adjustedDim (C.S z') g t k ≤ adjustedDim (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, IsGeometricValuation K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    0 ≤ adjustedOrder (C.S z) g t k d := by
  have ofFunction : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hPos12
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := edge_interp_eq_sub_movement C he k hg0 hPos12 hT hFlat3
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ adjustedOrder (C.S z) g t k d := by
      by_contra h; push_neg at h; nlinarith
    exact_mod_cast this
  · have mem_family := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have hSmul3 := (hR' t (hR t htBound5).1).2.2
    have mulVec_mem := (hR' t⁻¹ (hR t htBound5).2).2.2
    rw [map_inv₀, valuation_order_inv2 (ofFunction d)] at mulVec_mem
    have : secondaryOrder ((C.S z).w d t) = 0 := by omega
    unfold adjustedOrder; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact mem_family
  · have hP : IsGeometricValuation K u := ⟨hu1, hu2⟩
    have hCoeffZeroNe := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨intervalProjection2, htLower⟩ := hu t hT.2.1
    obtain ⟨-, hi1⟩ := hu t⁻¹ hT.2.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    unfold adjustedOrder; rw [eg]
    rcases lt_trichotomy (size2 ((C.S z).projectedUnitValuation t)) 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le)]
      have := htLower (lt_one_of_dim_neg9 (ofFunction d) (by rw [(C.S z).size]; exact h)).le
      rw [max_eq_left this, one_pow] at hCoeffZeroNe
      simpa using order_nonneg_of_dim_zero_le_one (un g hg0) (hu1 g) hCoeffZeroNe
    · rw [if_neg (by rw [h]; exact lt_irrefl _)]
      have := htLower (le_one_of_dim_nonpos_of_order_nonneg (ofFunction d) (by rw [(C.S z).size, h]) (by rw [hFlat3 h d]))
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

theorem order_lower_bound_of_edge_max (C : Complex 2 K F D base pairing_radical_bound) {z : C.V} (d :
    (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (hPos12 : t ≠ 0) (htBound5 : t ∈ base) (hT : g ∈ pairing_radical_bound ((C.S z).δ d) ∧ t ∈ pairing_radical_bound ((C.S z).δ d))
    (h0 : size2 ((C.S z).projectedUnitValuation t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → adjustedDim (C.S z') g t k ≤ adjustedDim (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, IsGeometricValuation K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    k * min 0 (secondaryOrder ((C.S z).w d t)) ≤ secondaryOrder ((C.S z).w d g) := by
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := edge_interp_of_dim_eq_zero C he k hg0 hPos12 hT h0
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ ((secondaryOrder ((C.S z).w d g) - k * min 0 (secondaryOrder ((C.S z).w d t)) : ℤ) : ℝ) := by
      by_contra h; push_neg at h; nlinarith
    have h2 : 0 ≤ secondaryOrder ((C.S z).w d g) - k * min 0 (secondaryOrder ((C.S z).w d t)) := by exact_mod_cast this
    omega
  · have mem_family := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have hSmul3 := (hR' t (hR t htBound5).1).2.2
    have : min 0 (secondaryOrder ((C.S z).w d t)) = 0 := min_eq_left hSmul3
    rw [this, mul_zero]; exact mem_family
  · have hP : IsGeometricValuation K u := ⟨hu1, hu2⟩
    have hCoeffZeroNe := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨intervalProjection2, -⟩ := hu t hT.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    rw [eg, intervalProjection2]
    rcases le_total 0 (secondaryOrder (u t)) with h | h
    · rw [min_eq_left h, mul_zero]
      rw [max_eq_left (le_one_of_dim_nonpos_of_order_nonneg (un t hPos12) (by rw [hu1]) h), one_pow] at hCoeffZeroNe
      exact order_nonneg_of_dim_zero_le_one (un g hg0) (hu1 g) hCoeffZeroNe
    · rw [min_eq_right h]
      rw [max_eq_right (one_le_of_dim_zero_order_nonpos (un t hPos12) (hu1 t) h)] at hCoeffZeroNe
      rcases (le_iff_dim_lt_or_eq_and_order_ge2 (un g hg0) (pow_ne_zero _ (un t hPos12))).1 hCoeffZeroNe with h' | ⟨-, h'⟩
      · rw [hu1, dim_pow (un t hPos12), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [valuation_order_pow14 (un t hPos12)] at h'; exact h'

theorem movement_zero_of_nonneg (S : DirectionalValuationSystem 2 K F D) {g t : F} (k : ℕ) (nonneg : ∀ d,
    0 ≤ adjustedOrder S g t k d) : ∀ d, adjustedOrder S g t k d = 0 := by
  have fg := S.fin g
  have exists_finite_type_of_affine := S.fin t
  have fin : (Function.support fun d => adjustedOrder S g t k d).Finite := by
    refine (fg.union exists_finite_type_of_affine).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [adjustedOrder, h.1, h.2])
  have sum : ∑ᶠ d, adjustedOrder S g t k d = 0 := by
    unfold adjustedOrder
    by_cases h : 0 < size2 (S.projectedUnitValuation t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (exists_finite_type_of_affine.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => secondaryOrder (S.w d t)) (k : ℤ), S.sum g, S.sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact S.sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

section reorderCoordinates
variable (C : Complex 2 K F D base pairing_radical_bound) (equalHalvesIndicator : (F → F) → F) (t : F) (k : ℕ) (θ : ℝ)

def vertexScore (z : C.V) : ℝ := if equalHalvesIndicator (C.S z).δ0 = 0 then θ else adjustedDim (C.S z)
    (equalHalvesIndicator (C.S z).δ0) t k

structure StructuralData : Prop where
  tm : ∀ δ, equalHalvesIndicator δ ∈ pairing_radical_bound δ ∧ t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ
  hFlatRep : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) → equalHalvesIndicator δ ∈ R
  pl : ∀ (δ : F → F) (u : Valuation F Γ), IsGeometricValuation K u → (∀ x, u (δ x) ≤ u x) → u (equalHalvesIndicator δ) ≤ max 1 (u t) ^ k
  cl : ∀ z (d : (C.S z).Dir), (C.S z).projectedUnitValuation (equalHalvesIndicator ((C.S z).δ d) - equalHalvesIndicator (C.S z).δ0) = 0 ∨
    size2 ((C.S z).projectedUnitValuation (equalHalvesIndicator ((C.S z).δ d) - equalHalvesIndicator (C.S z).δ0)) ≤
        θ + k * max 0 (size2 ((C.S z).projectedUnitValuation t))
end reorderCoordinates

variable {C : Complex 2 K F D base pairing_radical_bound} {equalHalvesIndicator : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem valuations_eq_above_threshold (hF : StructuralData C equalHalvesIndicator t k θ) {z : C.V} (h0 :
    equalHalvesIndicator (C.S z).δ0 ≠ 0)
    (hM : θ < adjustedDim (C.S z) (equalHalvesIndicator (C.S z).δ0) t k) (d : (C.S z).Dir) :
    (C.S z).projectedUnitValuation (equalHalvesIndicator ((C.S z).δ d)) = (C.S z).projectedUnitValuation
        (equalHalvesIndicator (C.S z).δ0) ∧
      ∀ d', (C.S z).w d' (equalHalvesIndicator ((C.S z).δ d)) = (C.S z).w d' (equalHalvesIndicator (C.S z).δ0) := by
  have := valuations_add_eq_of_dim_lt (C.S z) h0 (h := equalHalvesIndicator ((C.S z).δ d) - equalHalvesIndicator (C.S z).δ0) (by
    rcases hF.cl z d with h | h
    · exact Or.inl h
    · right; unfold adjustedDim at hM; linarith)
  rwa [add_sub_cancel] at this

theorem direction_interp_le_max_score (hF : StructuralData C equalHalvesIndicator t k θ) (z : C.V) (d :
    (C.S z).Dir) (hd : equalHalvesIndicator ((C.S z).δ d) ≠ 0) :
    adjustedDim (C.S z) (equalHalvesIndicator ((C.S z).δ d)) t k ≤ max (vertexScore C equalHalvesIndicator t k θ z) θ := by
  have e : equalHalvesIndicator ((C.S z).δ d) = equalHalvesIndicator (C.S z).δ0 + (equalHalvesIndicator ((C.S z).δ d) -
      equalHalvesIndicator (C.S z).δ0) := by ring
  have nd : (C.S z).projectedUnitValuation (equalHalvesIndicator ((C.S z).δ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have exists_level := (C.S z).projectedUnitValuation.map_add (equalHalvesIndicator (C.S z).δ0)
      (equalHalvesIndicator ((C.S z).δ d) - equalHalvesIndicator (C.S z).δ0)
  rw [← e] at exists_level
  unfold vertexScore adjustedDim
  rcases max_cases ((C.S z).projectedUnitValuation (equalHalvesIndicator (C.S z).δ0)) ((C.S z).projectedUnitValuation
      (equalHalvesIndicator ((C.S z).δ d) - equalHalvesIndicator (C.S z).δ0)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at exists_level
    by_cases h0 : equalHalvesIndicator (C.S z).δ0 = 0
    · rw [h0, map_zero] at exists_level; exact absurd (le_antisymm exists_level zero_le') nd
    · rw [if_neg h0]
      have := dim_le_of_le18 nd ((Valuation.ne_zero_iff _).2 h0) exists_level
      exact le_max_of_le_left (by linarith)
  · rw [hm] at exists_level
    have newNodes : (C.S z).projectedUnitValuation (equalHalvesIndicator ((C.S z).δ d) - equalHalvesIndicator
        (C.S z).δ0) ≠ 0 := fun e0 => by
      rw [e0] at exists_level; exact nd (le_antisymm exists_level zero_le')
    have l1 := dim_le_of_le18 nd newNodes exists_level
    rcases hF.cl z d with h | h
    · exact absurd h newNodes
    · exact le_max_of_le_right (by linarith)

theorem movement_zero_and_score_eq_at_max (hF : StructuralData C equalHalvesIndicator t k θ) {z : C.V} (hPos12 :
    t ≠ 0) (htBound5 : t ∈ base)
    (hFlat3 : size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0)
    (hM : θ < vertexScore C equalHalvesIndicator t k θ z) (hmax : ∀ z', vertexScore C equalHalvesIndicator t k θ z' ≤
        vertexScore C equalHalvesIndicator t k θ z) :
    (∀ d, adjustedOrder (C.S z) (equalHalvesIndicator (C.S z).δ0) t k d = 0) ∧
      ∀ z' d d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → vertexScore C equalHalvesIndicator t k θ z' = vertexScore C equalHalvesIndicator t k θ z := by
  have h0 : equalHalvesIndicator (C.S z).δ0 ≠ 0 := fun h => by unfold vertexScore at hM; rw [if_pos h] at hM; exact lt_irrefl _ hM
  have hBezout3 : vertexScore C equalHalvesIndicator t k θ z = adjustedDim (C.S z) (equalHalvesIndicator
      (C.S z).δ0) t k := by unfold vertexScore; rw [if_neg h0]
  rw [hBezout3] at hM hmax
  have cd := valuations_eq_above_threshold hF h0 hM
  have nd : ∀ d, equalHalvesIndicator ((C.S z).δ d) ≠ 0 := fun d h => by
    have := (cd d).1; rw [h, map_zero] at this; exact h0 ((Valuation.zero_iff _).1 this.symm)
  have pd : ∀ d, adjustedDim (C.S z) (equalHalvesIndicator ((C.S z).δ d)) t k = adjustedDim (C.S z)
      (equalHalvesIndicator (C.S z).δ0) t k := fun d => by
    unfold adjustedDim; rw [(cd d).1]
  have eventually_low_gap_top : ∀ d z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → adjustedDim (C.S z') (equalHalvesIndicator
      ((C.S z).δ d)) t k ≤ adjustedDim (C.S z) (equalHalvesIndicator ((C.S z).δ d)) t k := by
    intro d z' d' he
    have hDeltaEq : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
    rw [pd d, hDeltaEq]
    refine (direction_interp_le_max_score hF z' d' (hDeltaEq ▸ nd d)).trans (max_le (hmax z') hM.le)
  have nonneg : ∀ d, 0 ≤ adjustedOrder (C.S z) (equalHalvesIndicator (C.S z).δ0) t k d := fun d => by
    have := movement_nonneg_of_edge_max C d k (nd d) hPos12 htBound5 (hF.tm _) hFlat3 (eventually_low_gap_top d)
      (fun R hR hR' => hF.hFlatRep R hR _ hR') (fun u hu hu' => hF.pl _ u hu hu')
    unfold adjustedOrder at this ⊢; rwa [(cd d).2 d] at this
  have zero := movement_zero_of_nonneg (C.S z) k nonneg
  refine ⟨zero, fun z' d d' he => le_antisymm (hBezout3 ▸ hmax z') ?_⟩
  have hDeltaEq : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
  obtain ⟨len, -, e⟩ := edge_interp_eq_sub_movement C he k (nd d) hPos12 (hF.tm _) hFlat3
  have hZero : adjustedOrder (C.S z) (equalHalvesIndicator ((C.S z).δ d)) t k d = 0 := by
    have := zero d; unfold adjustedOrder at this ⊢; rwa [(cd d).2 d]
  rw [hZero, Int.cast_zero, mul_zero, sub_zero, pd d] at e
  have := direction_interp_le_max_score hF z' d' (hDeltaEq ▸ nd d)
  rw [← hDeltaEq, e] at this
  rw [hBezout3]
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 hM)

theorem exists_gauss_vertex_at_max (hF : StructuralData C equalHalvesIndicator t k θ) (hPos12 : t ≠ 0) (htBound5 : t ∈ base)
    (hFlat3 : ∀ z : C.V, ¬ isGaussVertex C t z → size2 ((C.S z).projectedUnitValuation t) = 0 →
        ∀ d, secondaryOrder ((C.S z).w d t) = 0) {z : C.V}
    (hM : θ < vertexScore C equalHalvesIndicator t k θ z) (hmax : ∀ z', vertexScore C equalHalvesIndicator t k θ z' ≤
        vertexScore C equalHalvesIndicator t k θ z) {x0 : C.V} (hx0 : isGaussVertex C t x0) :
    ∃ x, isGaussVertex C t x ∧ vertexScore C equalHalvesIndicator t k θ x = vertexScore C equalHalvesIndicator t k θ z := by
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      (∃ x, isGaussVertex C t x ∧ vertexScore C equalHalvesIndicator t k θ x =
          vertexScore C equalHalvesIndicator t k θ z) ∨ vertexScore C equalHalvesIndicator t k θ y =
          vertexScore C equalHalvesIndicator t k θ z := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail y y' _ hYY ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases hWitness : isGaussVertex C t y
        · exact Or.inl ⟨y, hWitness, h⟩
        · obtain ⟨d, d', he⟩ := hYY
          right
          have := (movement_zero_and_score_eq_at_max hF hPos12 htBound5 (hFlat3 y hWitness) (by rw [h]; exact hM)
              (fun z' => by rw [h]; exact hmax z')).2 y' d d' he
          rw [this, h]
  rcases key x0 (vertex_path_connected C _ _) with h | h
  · exact h
  · exact ⟨x0, hx0, h⟩

theorem one_le_gauss_sub_const {t : F} {w : Valuation F Γ} (hw : w ∈ gaussValuations K t) (c : K) : 1 ≤ w (t - ι c) := by
  have e := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      if_neg one_ne_zero, sub_zero]; exact one_ne_zero
  have := Finset.le_sup (f := fun n => w (ι ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← e] at this
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero,
    map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  exact this

theorem both (S : DirectionalValuationSystem 2 K F D) {A B : F} {M : ℝ} (hA : A ≠ 0) (hMAux8 :
    size2 (S.projectedUnitValuation A) = M) (hM : 0 < M)
    (hB : B = 0 ∨ size2 (S.projectedUnitValuation B) ≤ M) (hs : S.projectedUnitValuation (A + B) ≤ 1) : B ≠ 0 ∧
        size2 (S.projectedUnitValuation B) = M := by
  have n746359 : S.projectedUnitValuation A ≠ 0 := (Valuation.ne_zero_iff _).2 hA
  by_contra hc
  have lt : S.projectedUnitValuation B = 0 ∨ size2 (S.projectedUnitValuation B) < size2 (S.projectedUnitValuation A) := by
    by_cases prodB : B = 0
    · exact Or.inl (by rw [prodB, map_zero])
    · right; rcases hB with h | h
      · exact absurd h prodB
      · rw [hMAux8]; exact lt_of_le_of_ne h fun e => hc ⟨prodB, e⟩
  have := (valuations_add_eq_of_dim_lt S hA lt).1
  rw [this] at hs
  have := dim_nonpos_of_le_one n746359 hs
  linarith

theorem false_of_max_attained_and_sum_small {altIndicator : (F → F) →
    F} (hF : StructuralData C equalHalvesIndicator t 3 θ) (hF' : StructuralData C altIndicator t 3 θ) (hθ :
    θ < 0) (hPos12 : t ≠ 0)
    (htBound5 : t ∈ base) {x : C.V} (hx : isGaussVertex C t x) {M : ℝ} (hM : 0 < M)
    (hY : ∀ z, vertexScore C equalHalvesIndicator t 3 θ z ≤ M) (hY' : ∀ z, vertexScore C altIndicator t 3 θ z ≤ M)
    (hat : vertexScore C equalHalvesIndicator t 3 θ x = M ∨ vertexScore C altIndicator t 3 θ x = M)
    (hs : (C.S x).projectedUnitValuation (t ^ 7 * equalHalvesIndicator (C.S x).δ0 + altIndicator (C.S x).δ0) ≤ 1) : False := by
  set S := C.S x with hS
  have t1 : S.projectedUnitValuation t = 1 := gauss_value_parameter hx
  have relativeMass : size2 (S.projectedUnitValuation t) = 0 := by rw [t1, dim_one15]
  have ofFunction : ∀ d, S.w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hPos12
  have hSquareInterp : ∀ g : F, adjustedDim S g t 3 = size2 (S.projectedUnitValuation g) :=
      fun g => by unfold adjustedDim; rw [relativeMass, max_self, mul_zero, sub_zero]
  have evenLinearForm : ∀ (G : (F → F) → F), G S.δ0 ≠ 0 → vertexScore C G t 3 θ x =
      size2 (S.projectedUnitValuation (G S.δ0)) := fun G h => by
    unfold vertexScore; rw [if_neg h, hSquareInterp]
  have hAtZero3 : ∀ (G : (F → F) → F), G S.δ0 = 0 ∨ size2 (S.projectedUnitValuation (G S.δ0)) ≤ vertexScore C G t 3 θ x := fun G => by
    by_cases h : G S.δ0 = 0
    · exact Or.inl h
    · exact Or.inr (evenLinearForm G h).ge
  have hPowSevenLe : ∀ g : F, S.projectedUnitValuation (t ^ 7 * g) = S.projectedUnitValuation g :=
      fun g => by rw [map_mul, map_pow, t1, one_pow, one_mul]
  obtain ⟨approxPoint, TorsionDescent, hAltNe, hAltDim⟩ : equalHalvesIndicator S.δ0 ≠ 0 ∧
      size2 (S.projectedUnitValuation (equalHalvesIndicator S.δ0)) = M ∧ altIndicator S.δ0 ≠ 0 ∧
      size2 (S.projectedUnitValuation (altIndicator S.δ0)) = M := by
    rcases hat with h | h
    · have h0 : equalHalvesIndicator S.δ0 ≠ 0 := fun e => by unfold vertexScore at h; rw [if_pos e] at h; linarith
      have hm : size2 (S.projectedUnitValuation (equalHalvesIndicator S.δ0)) = M := by rw [← evenLinearForm _ h0]; exact h
      have := both S (A := t ^ 7 * equalHalvesIndicator S.δ0) (B := altIndicator S.δ0) (mul_ne_zero
          (pow_ne_zero _ hPos12) h0) (by rw [hPowSevenLe, hm]) hM
        (by rcases hAtZero3 altIndicator with e | e; exact Or.inl e; exact Or.inr (e.trans (hY' x))) hs
      exact ⟨h0, hm, this⟩
    · have h0 : altIndicator S.δ0 ≠ 0 := fun e => by unfold vertexScore at h; rw [if_pos e] at h; linarith
      have hm : size2 (S.projectedUnitValuation (altIndicator S.δ0)) = M := by rw [← evenLinearForm _ h0]; exact h
      have := both S (A := altIndicator S.δ0) (B := t ^ 7 * equalHalvesIndicator S.δ0) h0 hm hM
        (by rcases hAtZero3 equalHalvesIndicator with e | e
            · exact Or.inl (by rw [e, mul_zero])
            · exact Or.inr (by rw [hPowSevenLe]; exact e.trans (hY x))) (by rwa [add_comm])
      have approxPoint : equalHalvesIndicator S.δ0 ≠ 0 := fun e => this.1 (by rw [e, mul_zero])
      exact ⟨approxPoint, by rw [← hPowSevenLe]; exact this.2, h0, hm⟩
  have placeOrders : ∀ (G : (F → F) → F), StructuralData C G t 3 θ → G S.δ0 ≠ 0 → size2 (S.projectedUnitValuation (G S.δ0)) = M →
      (∀ z, vertexScore C G t 3 θ z ≤ M) → ∀ d, 3 * min 0 (secondaryOrder (S.w d t)) ≤ secondaryOrder (S.w d (G S.δ0)) := by
    intro G hG hStepAux5 depthScaleCeiling hGM d
    have hM' : θ < adjustedDim S (G S.δ0) t 3 := by rw [hSquareInterp, depthScaleCeiling]; linarith
    have cd := valuations_eq_above_threshold hG hStepAux5 hM'
    have nd : G (S.δ d) ≠ 0 := fun h => by
      have := (cd d).1; rw [h, map_zero] at this; exact hStepAux5 ((Valuation.zero_iff _).1 this.symm)
    have := order_lower_bound_of_edge_max C d 3 nd hPos12 htBound5 ⟨(hG.tm _).1, (hG.tm _).2.1⟩ relativeMass (fun z' d' he => by
        have hDeltaEq : S.δ d = (C.S z').δ d' := (C.edge _ _ he).1
        rw [hDeltaEq]
        refine (direction_interp_le_max_score hG z' d' (hDeltaEq ▸ nd)).trans (max_le (hGM z') ?_) |>.trans (le_of_eq ?_)
        · linarith
        · rw [← hDeltaEq, hSquareInterp, (cd d).1, depthScaleCeiling])
      (fun R hR hR' => hG.hFlatRep R hR _ hR') (fun u hu hu' => hG.pl _ u hu hu')
    rwa [(cd d).2 d] at this
  have hYOrder := placeOrders equalHalvesIndicator hF approxPoint TorsionDescent hY
  have hAltAux := placeOrders altIndicator hF' hAltNe hAltDim hY'
  have equivariant_lift_exists : ∀ d, secondaryOrder (S.w d (altIndicator S.δ0)) = 7 * secondaryOrder (S.w d t) +
      secondaryOrder (S.w d (equalHalvesIndicator S.δ0)) := by
    intro d
    have a0 : S.w d (t ^ 7 * equalHalvesIndicator S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero
        (pow_ne_zero _ hPos12) approxPoint)
    have prodB : S.w d (altIndicator S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 hAltNe
    have optionExtend : secondaryOrder (S.w d (t ^ 7 * equalHalvesIndicator S.δ0)) = 7 * secondaryOrder (S.w d t) +
        secondaryOrder (S.w d (equalHalvesIndicator S.δ0)) := by
      rw [map_mul, map_pow, valuation_order_mul24 (pow_ne_zero _ (ofFunction d)) ((Valuation.ne_zero_iff _).2 approxPoint),
          valuation_order_pow14 (ofFunction d)]; push_cast; ring
    rw [← optionExtend]
    by_contra hNonzero
    have la : size2 (S.w d (t ^ 7 * equalHalvesIndicator S.δ0)) = M := by rw [S.size, hPowSevenLe, TorsionDescent]
    have lb : size2 (S.w d (altIndicator S.δ0)) = M := by rw [S.size, hAltDim]
    have hs2 : size2 (S.w d (t ^ 7 * equalHalvesIndicator S.δ0 + altIndicator S.δ0)) ≤ 0 := by
      rw [S.size]
      by_cases z0 : t ^ 7 * equalHalvesIndicator S.δ0 + altIndicator S.δ0 = 0
      · rw [z0, map_zero]; simp [size2]
      · exact dim_nonpos_of_le_one ((Valuation.ne_zero_iff _).2 z0) hs
    rcases lt_or_gt_of_ne (show S.w d (t ^ 7 * equalHalvesIndicator S.δ0) ≠ S.w d (altIndicator S.δ0) from fun e =>
        hNonzero (by rw [e])) with h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, lb] at hs2; linarith
    · rw [(S.w d).map_add_eq_of_lt_left h, la] at hs2; linarith
  have some : ∃ d, secondaryOrder (S.w d t) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ := S.regular t fun d => le_one_of_dim_nonpos_of_order_nonneg (ofFunction d) (by rw [S.size,
        relativeMass]) (by rw [h d])
    exact not_lt.2 (one_le_gauss_sub_const hx c) hc
  have nonneg : ∀ d, 0 ≤ secondaryOrder (S.w d (altIndicator S.δ0)) - 5 * secondaryOrder (S.w d t) := fun d => by
    have := hYOrder d; have := hAltAux d; have := equivariant_lift_exists d
    rcases le_total 0 (secondaryOrder (S.w d t)) with h | h
    · rw [min_eq_left h] at *; omega
    · rw [min_eq_right h] at *; omega
  have hFixQ := S.fin (altIndicator S.δ0)
  have exists_finite_type_of_affine := S.fin t
  have fin : (Function.support fun d => secondaryOrder (S.w d (altIndicator S.δ0)) - 5 * secondaryOrder (S.w d t)).Finite := by
    refine (hFixQ.union exists_finite_type_of_affine).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [h.1, h.2])
  have sum : ∑ᶠ d, (secondaryOrder (S.w d (altIndicator S.δ0)) - 5 * secondaryOrder (S.w d t)) = 0 := by
    rw [finsum_sub_distrib hFixQ (exists_finite_type_of_affine.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
      ← mul_finsum (fun d => secondaryOrder (S.w d t)) (5 : ℤ), S.sum, S.sum]; simp
  obtain ⟨d, hd⟩ := some
  have := single_le_finsum d fin nonneg
  rw [sum] at this
  have := hYOrder d; have := hAltAux d; have := equivariant_lift_exists d
  rcases le_total 0 (secondaryOrder (S.w d t)) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem paired_scores_nonpos {altIndicator : (F → F) → F} (hF : StructuralData C equalHalvesIndicator t 3 θ)
    (hF' : StructuralData C altIndicator t 3 θ) (hθ : θ < 0) (hPos12 : t ≠ 0)
    (htBound5 : t ∈ base) (hFlat3 : ∀ z : C.V, ¬ isGaussVertex C t z → size2 ((C.S z).projectedUnitValuation t) = 0 →
        ∀ d, secondaryOrder ((C.S z).w d t) = 0)
    {x0 : C.V} (hx0 : isGaussVertex C t x0)
    (hs : ∀ x, isGaussVertex C t x → (C.S x).projectedUnitValuation (t ^ 7 * equalHalvesIndicator (C.S x).δ0 +
        altIndicator (C.S x).δ0) ≤ 1) :
    ∀ z, vertexScore C equalHalvesIndicator t 3 θ z ≤ 0 ∧ vertexScore C altIndicator t 3 θ z ≤ 0 := by
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => max (vertexScore C equalHalvesIndicator t 3 θ z) (vertexScore C altIndicator t 3 θ z)
  have hY : ∀ z', vertexScore C equalHalvesIndicator t 3 θ z' ≤ max (vertexScore C equalHalvesIndicator t 3 θ z)
      (vertexScore C altIndicator t 3 θ z) :=
    fun z' => (le_max_left _ _).trans (hz z')
  have hY' : ∀ z', vertexScore C altIndicator t 3 θ z' ≤ max (vertexScore C equalHalvesIndicator t 3 θ z)
      (vertexScore C altIndicator t 3 θ z) :=
    fun z' => (le_max_right _ _).trans (hz z')
  suffices h : max (vertexScore C equalHalvesIndicator t 3 θ z) (vertexScore C altIndicator t 3 θ z) ≤ 0 from fun z' =>
      ⟨(hY z').trans h, (hY' z').trans h⟩
  by_contra hM
  push_neg at hM
  rcases max_choice (vertexScore C equalHalvesIndicator t 3 θ z) (vertexScore C altIndicator t 3 θ z) with e | e
  · obtain ⟨x, hx, hxe⟩ := exists_gauss_vertex_at_max hF hPos12 htBound5 hFlat3 (z := z) (by rw [← e]; linarith)
      (fun z' => by rw [← e]; exact hY z') hx0
    exact false_of_max_attained_and_sum_small hF hF' hθ hPos12 htBound5 hx hM hY hY' (Or.inl (by rw [hxe, e])) (hs x hx)
  · obtain ⟨x, hx, hxe⟩ := exists_gauss_vertex_at_max hF' hPos12 htBound5 hFlat3 (z :=
      z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY' z') hx0
    exact false_of_max_attained_and_sum_small hF hF' hθ hPos12 htBound5 hx hM hY hY' (Or.inr (by rw [hxe, e])) (hs x hx)

theorem conv {w : Valuation F Γ} {g t : F} {k : ℕ} (hg : g ≠ 0) (ht : t ≠ 0) (exp_factorization_near_one :
    size2 (w g) = 0) (base_lt_of_all_directions_lt : size2 (w t) = 0)
    (ho : k * min 0 (secondaryOrder (w t)) ≤ secondaryOrder (w g)) : w g ≤ max 1 (w t) ^ k := by
  have hNormSmul : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have ofFunction : w t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total 0 (secondaryOrder (w t)) with h | h
  · rw [min_eq_left h, mul_zero] at ho
    rw [max_eq_left (le_one_of_dim_nonpos_of_order_nonneg ofFunction base_lt_of_all_directions_lt.le h), one_pow]
    exact le_one_of_dim_nonpos_of_order_nonneg hNormSmul exp_factorization_near_one.le ho
  · rw [min_eq_right h] at ho
    rw [max_eq_right (one_le_of_dim_zero_order_nonpos ofFunction base_lt_of_all_directions_lt h)]
    refine (le_iff_dim_lt_or_eq_and_order_ge2 hNormSmul (pow_ne_zero _ ofFunction)).2 (Or.inr ⟨by rw [dim_pow ofFunction,
        base_lt_of_all_directions_lt, exp_factorization_near_one, mul_zero], ?_⟩)
    rw [valuation_order_pow14 ofFunction]; exact ho

theorem direction_bound_of_score_nonpos (hF : StructuralData C equalHalvesIndicator t k θ) (hθ : θ < 0) (hPos12 :
    t ≠ 0) (htBound5 : t ∈ base) (hb : ∀ z, vertexScore C equalHalvesIndicator t k θ z ≤ 0)
    {x : C.V} (hx : isGaussVertex C t x) (d : (C.S x).Dir) :
    (C.S x).w d (equalHalvesIndicator (C.S x).δ0) ≤ max 1 ((C.S x).w d t) ^ k := by
  have t1 : (C.S x).projectedUnitValuation t = 1 := gauss_value_parameter hx
  have relativeMass : size2 ((C.S x).projectedUnitValuation t) = 0 := by rw [t1, dim_one15]
  have hSquareInterp : ∀ g : F, adjustedDim (C.S x) g t k = size2 ((C.S x).projectedUnitValuation g) :=
      fun g => by unfold adjustedDim; rw [relativeMass, max_self, mul_zero, sub_zero]
  by_cases hStepAux5 : equalHalvesIndicator (C.S x).δ0 = 0
  · rw [hStepAux5, map_zero]; exact zero_le'
  have hl : size2 ((C.S x).projectedUnitValuation (equalHalvesIndicator (C.S x).δ0)) ≤ 0 := by
    have := hb x; unfold vertexScore at this; rw [if_neg hStepAux5, hSquareInterp] at this; exact this
  rcases hl.lt_or_eq with h | h
  · exact (dir_lt_one_of_base_lt_one (S := C.S x) d (lt_one_of_dim_neg9 ((Valuation.ne_zero_iff _).2 hStepAux5) h)).le.trans
      (one_le_pow₀ (le_max_left _ _))
  · have hM' : θ < adjustedDim (C.S x) (equalHalvesIndicator (C.S x).δ0) t k := by rw [hSquareInterp, h]; exact hθ
    have cd := valuations_eq_above_threshold hF hStepAux5 hM'
    have nd : equalHalvesIndicator ((C.S x).δ d) ≠ 0 := fun e => by
      have := (cd d).1; rw [e, map_zero] at this; exact hStepAux5    ((Valuation.zero_iff _).1 this.symm)
    have := order_lower_bound_of_edge_max C d k nd hPos12 htBound5 ⟨(hF.tm _).1, (hF.tm  _).2.1⟩ relativeMass (fun z' d' he => by
        have hDeltaEq : (C.S x).δ d = (C.S z').δ d' := (C.edge _    _ he).1
        rw [hDeltaEq]
        refine (direction_interp_le_max_score hF z' d' (hDeltaEq ▸ nd)).trans (max_le     (hb z') hθ.le) |>.trans (le_of_eq ?_)
        rw [← hDeltaEq, hSquareInterp, (cd d).1, h])
      (fun R hR hR' => hF.hFlatRep R hR _ hR') (fun u hu hu' =>     hF.pl _ u hu hu')
    rw [(cd d).2 d] at this
    exact conv hStepAux5 hPos12 (by rw [(C.S x).size, h]) (by rw [(C.S x).size, relativeMass]) this

end ArithmeticCore.GaussNorm.consequencesOfThetaComparison
