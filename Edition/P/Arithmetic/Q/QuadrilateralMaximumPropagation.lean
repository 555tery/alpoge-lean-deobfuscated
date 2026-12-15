/- Reading edition
Classifies coordinates by whether their valuations attain the maximum and propagates these
conditions across edges to derive a bound or a vanishing-order alternative.
-/

import P.Arithmetic.Q.QuadrilateralResidueExitDirection

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : SquareStepGraph D B T} {m : Fin 4} {w v : Valuation F Γ}
def withinBounds (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := ∀ i, i ≠ m → w (u i) = n746359 w u
def BelowMaximum (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := w (u m) < n746359 w u
def AllCoordinatesMaximal (u : Fin 4 → F) (w : Valuation F Γ) : Prop := ∀ i, w (u i) = n746359 w u
theorem valuation_le_coordinate_sup (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem all_maximal_or_exists_below_max (w : Valuation F Γ) (u : Fin 4 → F) : AllCoordinatesMaximal u w ∨ ∃ m, BelowMaximum u m w :=
  (Classical.em _).symm.imp (fun h i => le_antisymm (valuation_le_coordinate_sup w u i) (le_of_not_gt fun z => h ⟨i, z⟩)) id
theorem AllCoordinatesMaximal.within_bounds (h : AllCoordinatesMaximal u w) (m : Fin 4) : withinBounds u m w := fun i _ => h i
theorem valuation_pos_of_ne_zero (w : Valuation F Γ) {x : F} (h : x ≠ 0) : 0 < w x := zero_lt_iff.2 (w.ne_zero_iff.2 h)
theorem permuted_index_ne_of_ne_zero {i : Fin 4} (h : i ≠ 0) : permutePairs m id i ≠ m := fun z =>
    permute_index_ne_of_ne m i 0 h (z.trans (permute_index_zero m).symm)
theorem withinBounds.normalizedRatio (h : withinBounds u m w) (i : Fin 4) : w (normalizedRatio (permutePairs m u) i) =
    w (u (permutePairs m id i)) / n746359 w u := by
  rw [QuadrilateralBound.normalizedRatio, map_div₀, Valuation.map_neg, permute_apply_eq_index u m i,
      permute_apply_eq_index u m 3, h _ (permuted_index_ne_of_ne_zero (i := 3) (by decide))]
theorem coordinate_sup_pos (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) : 0 < n746359 w u :=
    (valuation_pos_of_ne_zero w (hu 0)).trans_le (valuation_le_coordinate_sup w u 0)
theorem withinBounds.valuation_normalized_ratio_eq_one_of_ne_zero (h : withinBounds u m w) (hu : ∀ i,
    u i ≠ 0) {i : Fin 4} (hi : i ≠ 0) : w (QuadrilateralBound.normalizedRatio (permutePairs m u) i) = 1 := by
  rw [h.normalizedRatio, h _ (permuted_index_ne_of_ne_zero hi), div_self (coordinate_sup_pos hu w).ne']
theorem withinBounds.normalized_ratio_properties (h : withinBounds u m w) (hu : ∀ i, u i ≠ 0) :
    w (QuadrilateralBound.normalizedRatio (permutePairs m u) 0) ≤ 1 ∧ (w (QuadrilateralBound.normalizedRatio
        (permutePairs m u) 0) < 1 ↔ BelowMaximum u m w) := by
  rw [h.normalizedRatio, permute_index_zero, div_le_one₀ (coordinate_sup_pos hu w), div_lt_one₀ (coordinate_sup_pos hu w)]
  exact ⟨valuation_le_coordinate_sup _ _ _, Iff.rfl⟩
theorem AllCoordinatesMaximal.normalized_ratio_properties (h : AllCoordinatesMaximal u w) (hu : ∀ i,
    u i ≠ 0) (m : Fin 4) : w (normalizedRatio (permutePairs m u) 0) = 1 :=
  le_antisymm ((h.within_bounds m).normalized_ratio_properties hu).1 (le_of_not_gt fun z =>
      (((h.within_bounds m).normalized_ratio_properties hu).2.1 z).ne (h m))
theorem log_deriv_error_permute (m i j : Fin 4) : logDerivError E (permutePairs m u) (permutePairs m θ) i j =
    logDerivError E u θ (permutePairs m id i) (permutePairs m id j) := by
  rw [logDerivError, logDerivError, logDerivDiff, logDerivDiff, permute_apply_eq_index u m i,
      permute_apply_eq_index u m j, permute_apply_eq_index θ m i, permute_apply_eq_index θ m j]
theorem base_maximal_of_direction_maximal (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {i : Fin 4} (h :
    S.w d (u i) = n746359 (S.w d) u) : S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u :=
  valuation_eq_max_iff.2 fun j => DirectionalValuationSystem.base_indicator_le_of_direction_le S d (valuation_eq_max_iff.1 h j)
theorem withinBounds.up {S : DirectionalValuationSystem 2 K F D} {d : S.Dir} (h : withinBounds u m (S.w d)) :
    withinBounds u m S.projectedUnitValuation := fun i hi => base_maximal_of_direction_maximal S d (h i hi)
theorem BelowMaximum.of_base2 {S : DirectionalValuationSystem 2 K F D} (h : BelowMaximum u m S.projectedUnitValuation)
    (d : S.Dir) : BelowMaximum u m (S.w d) :=
  (valuation_le_coordinate_sup _ _ _).lt_of_ne fun z => h.ne (base_maximal_of_direction_maximal S d z)
theorem base_lt_of_all_directions_lt (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} {Y : Γ} (hY :
    secondaryOrder Y = 0) (h : ∀ d, S.w d g < Y) : S.projectedUnitValuation g < Y :=
  (base_le_of_direction_le S d hY (h d).le).lt_of_ne fun z => by
    have n : g ≠ 0 := fun c => by simpa [c, ← z] using h d
    refine (h d).ne ((valuation_eq_base_of_order_eq_zero S d (order_eq_zero_of_forall_nonneg S d fun c => ?_)).trans z)
    have := (h c).le
    rw [← z, le_iff_dim_lt_or_eq_and_order_ge2 (by simpa) (by simpa), S.size, S.real2] at this
    exact (this.resolve_left (lt_irrefl _)).2
theorem target_matches {f : F} {Y : Γ} (h : Y < w f) : w (f - f) < w f := by rw [sub_self, map_zero]; exact zero_le'.trans_lt h
theorem maximal_of_ratio_bounds_transfer (hu : ∀ i, u i ≠ 0) (h : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1) {j : Fin 4}
    (hj : w (u j) = n746359 w u) : v (u j) = n746359 v u := valuation_eq_max_iff.2 fun i => by
  have := h i j (by rw [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero w (hu j))]; exact valuation_eq_max_iff.1 hj i)
  rwa [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero v (hu j))] at this

variable (C u) in
structure QuadrilateralCompatibility : Prop where
  ne : ∀ i, u i ≠ 0
  mem_roots_map_of_eval_eq_zero : ∀ e i j, u i / u j ∈ directionTestSet C e
  hNormHeight2 : ∀ e m, BelowMaximum u m (W C e) → withinBounds u m (W C e)
  mv : ∃ e : VertexDirection C, HasNonconstantReduction u (C.S e.1)
namespace QuadrilateralCompatibility
variable (h : QuadrilateralCompatibility u C)
include h
theorem nonempty_dir (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨e, _⟩ := h.mv
  C.forall_of_edge_closed (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨e.2⟩ x
theorem all_coordinates_maximal_of_label_symmetry {x : C.V} (a : HasNonconstantReduction u (C.S x)) :
    AllCoordinatesMaximal u (C.S x).projectedUnitValuation :=
    (all_maximal_or_exists_below_max _ _).resolve_right fun ⟨m, b⟩ =>
  not_label_symmetry_of_common_max h.ne _ (fun d => h.hNormHeight2 ⟨x, d⟩ m (b.of_base2 d) _ (permuted_index_ne_of_ne_zero
      (i := 1) (by decide))) a
theorem top {e e' : VertexDirection C} (he : C.Edge e e') {i : Fin 4} (a : W C e (u i) = n746359 (W C e) u) :
    W C e' (u i) = n746359 (W C e') u := valuation_eq_max_iff.2 fun j => (valuation_le_iff_across_edge C he (h.ne i)
        (h.mem_roots_map_of_eval_eq_zero e j i)).1 (valuation_eq_max_iff.1 a j)
theorem below_maximum_base_of_not_label_symmetry {x : C.V} (nb : ¬ HasNonconstantReduction u (C.S x)) {d :
    (C.S x).Dir} (a : BelowMaximum u m ((C.S x).w d)) : BelowMaximum u m (C.S x).projectedUnitValuation :=
  (valuation_le_coordinate_sup _ _ _).lt_of_ne fun z => a.ne (direction_max_of_base_max_no_symmetry h.ne _ nb z d)
theorem below_max_propagation (m : Fin 4) : BoundaryPropagation C (fun x => HasNonconstantReduction u (C.S x)) fun e =>
    BelowMaximum u m (W C e) :=
  ⟨fun _ _ he a => (valuation_le_coordinate_sup _ _ _).lt_of_ne fun z => a.ne (h.top (C.symm _ _ he) z),
    fun _ nb _ d' a => (h.below_maximum_base_of_not_label_symmetry nb a).of_base2 d', h.mv⟩
theorem all_maximal_propagation : BoundaryPropagation C (fun x => HasNonconstantReduction u (C.S x)) fun e =>
    AllCoordinatesMaximal u (W C e) :=
  ⟨fun _ _ he a i => h.top he (a i), fun _ nb d d' a i => direction_max_of_base_max_no_symmetry h.ne _ nb
      (base_maximal_of_direction_maximal _ d (a i)) d', h.mv⟩
theorem below_maximum_unique {e : VertexDirection C} {m' : Fin 4} (a : BelowMaximum u m (W C e)) (b :
    BelowMaximum u m' (W C e)) : m' = m :=
  by_contra fun z => b.ne (h.hNormHeight2 e m a m' z)
omit h in
theorem all_maximal_or_selected_below_max {x : C.V} (a : withinBounds u m (C.S x).projectedUnitValuation) :
    AllCoordinatesMaximal u (C.S x).projectedUnitValuation ∨ BelowMaximum u m (C.S x).projectedUnitValuation :=
  (all_maximal_or_exists_below_max _ _).imp_right fun ⟨k, b⟩ => (by_contra fun z => b.ne (a k z) : k = m) ▸ b
theorem uniform_bound_or_order_eq_zero (f : Fin 4 → F) (g : F) {Y : Γ} (approxPoint : Y ≠ 0) (hY : secondaryOrder Y =
    0) (hT : ∀ e m, f m ∈ directionTestSet C e ∧ g ∈ directionTestSet C e)
    (hC : ∀ x m, AllCoordinatesMaximal u (C.S x).projectedUnitValuation → Y < (C.S x).projectedUnitValuation (f m) ∨
        Y < (C.S x).projectedUnitValuation g → (C.S x).projectedUnitValuation (f m - g) <
        (C.S x).projectedUnitValuation g)
    (hS : ∀ e m, BelowMaximum u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (W C e (f m)))
    (hU : ∀ e, AllCoordinatesMaximal u (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (W C e g)) :
    ((∀ e m, BelowMaximum u m (W C e) → W C e (f m) ≤ Y) ∧ ∀ x m, withinBounds u m (C.S x).projectedUnitValuation →
        (C.S x).projectedUnitValuation (f m) ≤ Y) ∨
      ∀ e m, BelowMaximum u m (W C e) → f m ≠ 0 ∧ secondaryOrder (W C e (f m)) = 0 := by
  obtain ⟨p, p1, p2⟩ : ∃ p : VertexDirection C → F, (∀ e m, BelowMaximum u m (W C e) → p e = f m) ∧
      ∀ e, AllCoordinatesMaximal u (W C e) → p e = g :=
    ⟨fun e => if a : ∃ m, BelowMaximum u m (W C e) then f a.choose else g,
      fun e m a => (dif_pos ⟨m, a⟩).trans (congrArg f (h.below_maximum_unique a (Exists.choose_spec (⟨m,
          a⟩ : ∃ m, BelowMaximum u m (W C e))))),
      fun e a => dif_neg fun ⟨m, b⟩ => b.ne (a m)⟩
  have key : ∀ e : VertexDirection C, AllCoordinatesMaximal u (C.S e.1).projectedUnitValuation →
      Y < (C.S e.1).projectedUnitValuation (p e) ∨ Y < (C.S e.1).projectedUnitValuation g →
      (C.S e.1).projectedUnitValuation (p e - g) < (C.S e.1).projectedUnitValuation g := fun e a b => by
    rcases all_maximal_or_exists_below_max (W C e) u with c | ⟨m, c⟩
    · rw [p2 e c] at b ⊢; exact target_matches (b.elim id id)
    · rw [p1 e m c] at b ⊢; exact hC _ m a b
  refine (directional_maximum_dichotomy C p approxPoint hY (fun e => Or.inr ?_) (fun e e' he => ?_) (fun x d d' a => ?_) fun e => ?_).imp
    (fun a => ⟨fun e m b => p1 e m b ▸ a e, fun x m b => ?_⟩) fun a e m b => ?_
  · rcases all_maximal_or_exists_below_max (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ (hT e 0).2, (p1 e m c).symm ▸ (hT e m).1]
  · rcases all_maximal_or_exists_below_max (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e' (h.all_maximal_propagation.edge _ _ he c)).trans (p2 e c).symm,
        (p1 e' m ((h.below_max_propagation m).edge _ _ he c)).trans (p1 e m c).symm]
  · rcases all_maximal_or_exists_below_max (C.S x).projectedUnitValuation u with c | ⟨m, c⟩
    · have k1_2 := key ⟨x, d⟩ c (Or.inl a)
      have k2 := (C.S x).projectedUnitValuation.map_eq_of_sub_lt k1_2
      have := (C.S x).projectedUnitValuation.map_sub_lt (key ⟨x, d'⟩ c (Or.inr (a.trans_eq k2))) k1_2
      rwa [sub_sub_sub_cancel_right, ← k2] at this
    · rw [p1 ⟨x, d'⟩ m (c.of_base2 d'), ← p1 ⟨x, d⟩ m (c.of_base2 d)]; exact target_matches a
  · rcases all_maximal_or_exists_below_max (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ hU e c, (p1 e m c).symm ▸ hS e m c]
  · obtain ⟨d⟩ := h.nonempty_dir x
    have hK6 := base_le_of_direction_le _ d hY (a ⟨x, d⟩)
    rcases all_maximal_or_selected_below_max b with c | c
    · refine le_of_not_gt fun z => ?_
      have k1_2 := z.trans_eq ((C.S x).projectedUnitValuation.map_eq_of_sub_lt (hC x m c (Or.inl z)))
      exact hK6.not_gt (k1_2.trans_eq ((C.S x).projectedUnitValuation.map_eq_of_sub_lt (key ⟨x, d⟩ c (Or.inr k1_2))).symm)
    · exact p1 ⟨x, d⟩ m (c.of_base2 d) ▸ hK6
  · rw [← p1 e m b]
    exact ⟨fun z => by simpa [z] using (a e).1, (a e).2⟩
end QuadrilateralCompatibility

end ArithmeticCore.QuadrilateralBound
