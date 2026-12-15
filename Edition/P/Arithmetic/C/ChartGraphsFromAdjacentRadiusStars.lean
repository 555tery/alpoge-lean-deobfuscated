/- Reading edition
Connects outward and inward directions at consecutive grid radii and combines interval and
endpoint conditions to construct a finite graph for each chart.
-/

import P.Arithmetic.R.RefinedValuationRadiusStars
import P.Arithmetic.L.LogDerivativeBoundsAtZeroCenter

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes Classical
namespace RadiusTransitions

section GrowthParametersOfFewOptimal
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : SquareStepRayCover l D} {j : A.I}
  (Q : ExtendedGridPoint (A.c j))
local notation "K" => PadicAlgCl p

def hUpperBound7 (x : Q.V) : CenteredRadiusStar A j x.1.1 x.1.2 (chooseDiscRepresentative Q.Z x.1.2) :=
  (nonempty_centered_radius_star A j x.2.2.2.1 _ (Q.representative_close_and_supported x) fun _ _
      h => by rw [chooseDiscRepresentative, chooseDiscRepresentative, open_disc_eq_of_norm_sub_lt h]).some
abbrev GridDirection : Type := Σ x : Q.V, (hUpperBound7 Q x).S.Dir
def IsGridEdge (e e' : GridDirection Q) : Prop := e.2 = (hUpperBound7 Q e.1).top ∧ Q.ConsecutiveRadii e.1.1.2 e'.1.1.2 ∧
  ‖e.1.1.1 - e'.1.1.1‖ ≤ ‖e'.1.1.2‖ ∧ e'.2 = (hUpperBound7 Q e'.1).directionOfPoint e.1.1.1

theorem top_direction_spec (x : Q.V) : AdmissibleRadiusDirection (A.c j) x.1.1 x.1.2 true ∧
    IsDirectionalGermValuation A j x.1.1 x.1.2 true ((hUpperBound7 Q x).S.w (hUpperBound7 Q x).top) := by
  have h := ((hUpperBound7 Q x).side (hUpperBound7 Q x).top).1
  rw [(hUpperBound7 Q x).centeredTop] at h
  have a := x.2.2.2.1
  exact ⟨⟨a.1, a.2.1, by simpa using ⟨a.2.2.1, by simpa using a.2.2.2.le⟩⟩, by simpa using h⟩

theorem non_top_direction_spec (x : Q.V) (d : (hUpperBound7 Q x).S.Dir) (hd : d ≠ (hUpperBound7 Q x).top) :
    chooseDiscRepresentative Q.Z x.1.2 ((hUpperBound7 Q x).center2 d) = (hUpperBound7 Q x).center2 d ∧
        AdmissibleRadiusDirection (A.c j) ((hUpperBound7 Q x).center2 d) x.1.2 false ∧
    IsDirectionalGermValuation A j ((hUpperBound7 Q x).center2 d) x.1.2 false ((hUpperBound7 Q x).S.w d) := by
  obtain ⟨h1, h2⟩ := (hUpperBound7 Q x).all d hd
  have e := ((hUpperBound7 Q x).downSpec _ h1).2
  rw [← h2] at e
  have a := x.2.2.2.1
  refine ⟨e.symm, ⟨e ▸ (Q.representative_close_and_supported x _ h1).2, a.2.1, ?_⟩, by simpa [hd] using ((hUpperBound7 Q x).side d).1⟩
  rw [if_neg Bool.false_ne_true]
  exact ⟨a.2.2.1.le, move a.2.2.2 (by rwa [norm_sub_rev])⟩

theorem upper_target_not_top_and_center {e e' : GridDirection Q} (h : IsGridEdge Q e e') : e'.2 ≠
    (hUpperBound7 Q e'.1).top ∧ (hUpperBound7 Q e'.1).center2 e'.2 = e.1.1.1 := by
  have := (hUpperBound7 Q e'.1).downSpec _ h.2.2.1
  rw [Q.representative_at_next_radius e.1 h.2.1, ← h.2.2.2] at this
  exact this

theorem down_zero_not_top_and_center (x : Q.V) (h : x.1.1 = 0) :
    (hUpperBound7 Q x).directionOfPoint 0 ≠ (hUpperBound7 Q x).top ∧
        (hUpperBound7 Q x).center2 ((hUpperBound7 Q x).directionOfPoint 0) = 0 := by
  have hm : (0 : K) ∈ Q.Z ∩ openDisc 0 x.1.2 := ⟨Q.zero, center_mem_open_ball x.2.2.2.1.2.1⟩
  have := (hUpperBound7 Q x).downSpec 0 (by simp [h])
  rwa [chooseDiscRepresentative, if_pos ⟨0, hm⟩, chosen_eq_zero_of_zero_mem hm] at this

theorem rat_restricts_and_drop_nonpos_at_zero (hc : A.c j ≠ 0) (x : Q.V) (h : x.1.1 = 0) (d : (hUpperBound7 Q x).S.Dir)
    (hd : (hUpperBound7 Q x).center2 d = 0) :
    IsLogDerivativeCompatible (hUpperBound7 Q x).S d ∧ A.drop (j, (hUpperBound7 Q x).center2 d) ((hUpperBound7 Q x).S.w d) ≤ 0 := by
  refine ⟨rat_restricts_of_zero_center A j hc (h ▸ x.2.2.2.1) _ d (by rw [(hUpperBound7 Q x).projectedUnitValuation,
      h]) (hd ▸ ((hUpperBound7 Q x).side d).1), ?_⟩
  by_cases e : d = (hUpperBound7 Q x).top
  · subst e
    rw [(hUpperBound7 Q x).centeredTop]
    exact (direction_compatible_and_drop_bounds A j (top_direction_spec Q x).1 (top_direction_spec Q x).2).2.2.2 rfl
  · exact (direction_compatible_and_drop_bounds A j (non_top_direction_spec Q x d e).2.1 (non_top_direction_spec Q x d e).2.2).2.2.1 hc hd

theorem exists_upper_edge_of_larger_radius (x : Q.V) (h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖) : ∃ e', IsGridEdge Q ⟨x,
    (hUpperBound7 Q x).top⟩ e' := by
  obtain ⟨g, hg, hn⟩ := Q.exists_next_radius _ h
  obtain ⟨y, e, hy⟩ := Q.exists_vertex_covering_center x.2.1 hg (x.2.2.2.1.2.2.2.trans_le (max_le_max le_rfl hn.1.le))
  exact ⟨⟨y, (hUpperBound7 Q y).directionOfPoint x.1.1⟩, rfl, e ▸ hn, e ▸ hy, rfl⟩

theorem nonempty_chart_piece_of_grid (base : Set F) (T : A.I × K → Set F) (T' : K → Set F) (hT : ∀ a, T (j, a) ⊆ T' a)
    (hq : ∀ a, ∀ g ∈ base, ∀ h ∈ base, h / g ∈ T' a)
    (hDataZ : ∀ a, InOpenDiscOrAnnulus (A.c j) a → (∃ g ∈ base, secondaryOrder ((A.H j).u a g) ≠ 0) → a ∈ Q.Z)
    (hL : ∀ a ∈ Q.Z, ∀ σ w' ρ w, AdmissibleRadiusDirection (A.c j) a σ false →
        IsDirectionalGermValuation A j a σ false w' → AdmissibleRadiusDirection (A.c j) a ρ true →
      IsDirectionalGermValuation A j a ρ true w → Q.ConsecutiveRadii ρ σ → AffineValuationTransition (T' a) w w')
    (hE : ∀ a ∈ Q.Z, ∀ σ w', AdmissibleRadiusDirection (A.c j) a σ false → IsDirectionalGermValuation A j a σ false w' →
        InOpenDiscOrAnnulus (A.c j) a →
      (¬ ∃ g ∈ Q.G, ‖g‖ < ‖σ‖) → A.agreesWithPlaceOn (T' a) (j, a) w') : Nonempty (ChartPiece A base T j) := by
  obtain ⟨guardedPhi, t0, ofFunction, real_translation_iff_imaginary_sum⟩ := Q.top
  obtain ⟨xl, relativeMass, ln, hLabelCoord⟩ := Q.low
  have mono : ∀ {a w w'}, AffineValuationTransition (T' a) w w' → AffineValuationTransition (T (j, a)) w w' :=
    fun ⟨len, h1, h2⟩ => ⟨len, h1, fun g hg => h2 g (hT _ hg)⟩
  have hTransfer38 : ∀ {a w}, A.agreesWithPlaceOn (T' a) (j, a) w → A.agreesWithPlaceOn (T (j, a)) (j, a) w :=
    fun h => ⟨h.1, fun g hg => h.2 g (hT _ hg)⟩
  have liftExponent : ∀ e e', IsGridEdge Q e e' → (hUpperBound7 Q e.1).center2 e.2 = (hUpperBound7 Q e'.1).center2 e'.2 ∧
      AffineValuationTransition (T (j, (hUpperBound7 Q e.1).center2 e.2)) ((hUpperBound7 Q e.1).S.w e.2)
          ((hUpperBound7 Q e'.1).S.w e'.2) := by
    rintro ⟨x, d⟩ e' h
    obtain rfl : d = (hUpperBound7 Q x).top := h.1
    obtain ⟨h1, h2⟩ := upper_target_not_top_and_center Q h
    have h3 := (non_top_direction_spec Q e'.1 e'.2 h1).2
    rw [h2] at h3 ⊢
    dsimp only
    rw [(hUpperBound7 Q x).centeredTop]
    exact ⟨rfl, mono (hL _ x.2.1 _ _ _ _ h3.1 h3.2 (top_direction_spec Q x).1 (top_direction_spec Q x).2 h.2.1)⟩
  have firstCoord2 : ∀ e e', IsGridEdge Q e e' → e.1.1.1 = 0 → e'.1.1.1 = 0 := fun e e' h h0 =>
    Q.center_eq_zero_of_norm_le_radius _ (by simpa [h0] using h.2.2.1)
  have sum_abs_log_le_twice_height : ∀ a ∈ Q.Z, InOpenDiscOrAnnulus (A.c j) a → ∃ e : GridDirection Q,
      (hUpperBound7 Q e.1).center2 e.2 = a ∧
      A.agreesWithPlaceOn (T' a) (j, a) ((hUpperBound7 Q e.1).S.w e.2) := by
    intro a ha hi
    obtain ⟨hStepAux5, h0, -⟩ := Q.hundred_le_lam
    obtain ⟨g, hg, hn⟩ := Q.exists_next_radius 0 ⟨hStepAux5, h0, by simpa using (Q.radius2 hStepAux5 h0).1⟩
    obtain ⟨x, e, hx⟩ := Q.exists_vertex_covering_center ha hg (hi.2.elim (fun h => lt_max_of_lt_right (h ▸ hn.1)) lt_max_of_lt_left)
    subst e
    obtain ⟨h1, h2⟩ := (hUpperBound7 Q x).downSpec a hx
    have hm : a ∈ Q.Z ∩ closedDisc a 0 := ⟨ha, center_mem_closed_ball _ _⟩
    have h3 : chooseDiscRepresentative Q.Z x.1.2 a = a := by
      rw [chooseDiscRepresentative, Q.inter_open_disc_eq_inter_closed_disc ha hn, if_pos ⟨a, hm⟩]
      simpa [closedDisc, sub_eq_zero] using (chosen_mem_of_nonempty ⟨a, hm⟩).2
    have h4 := (non_top_direction_spec Q x _ h1).2
    rw [h2, h3] at h4
    exact ⟨⟨x, (hUpperBound7 Q x).directionOfPoint a⟩, h2.trans h3, hE a ha _ _ h4.1 h4.2 hi
      fun ⟨g', h', h''⟩ => hn.2 g' h' ⟨by simpa using (Q.radius2 g' h').1, h''⟩⟩
  refine ⟨{
    V := Q.V
    finite := Q.finite_vertices
    S := fun x => (hUpperBound7 Q x).S
    src := fun e => (j, (hUpperBound7 Q e.1).center2 e.2)
    upperRay := ?_
    Edge := fun e e' => IsGridEdge Q e e' ∨ IsGridEdge Q e' e
    symm := fun _ _ h => h.symm
    edge := ?_
    port := fun b => match b with
      | true => ⟨guardedPhi, (hUpperBound7 Q guardedPhi).top⟩
      | false => ⟨xl, (hUpperBound7 Q xl).directionOfPoint 0⟩
    srcPort := ?_
    link := ?_
    kinds := ?_
    conn := ?_
    core := fun x => A.c j ≠ 0 ∧ x.1.1 = 0
    up := fun x => (hUpperBound7 Q x).top
    permutePairing := fun x b => if b then (hUpperBound7 Q x).top else (hUpperBound7 Q x).directionOfPoint 0
    height := fun x => (Q.G.filter fun g => ‖g‖ < ‖x.1.2‖).card
    side := ?_
    portCases := ?_
    intersectionValSum := ?_
    full := ?_
    marks := ?_ }⟩
  · rintro ⟨x, d⟩
    by_cases e : d = (hUpperBound7 Q x).top
    · subst e
      have h := direction_compatible_and_drop_bounds A j (top_direction_spec Q x).1 (top_direction_spec Q x).2
      refine ⟨?_, ((hUpperBound7 Q x).side _).2, ?_⟩ <;> dsimp only <;> rw [(hUpperBound7 Q x).centeredTop]
      exacts [h.1, h.2.1]
    · have h := direction_compatible_and_drop_bounds A j (non_top_direction_spec Q x d e).2.1 (non_top_direction_spec Q x d e).2.2
      exact ⟨h.1, ((hUpperBound7 Q x).side _).2, h.2.1⟩
  · rintro e e' (h | h)
    · exact ⟨Prod.ext rfl (liftExponent e e' h).1, (liftExponent e e' h).2⟩
    · exact ⟨Prod.ext rfl (liftExponent e' e h).1.symm, (liftExponent e' e h).1 ▸ shared_interval_symm (liftExponent e' e h).2⟩
  · rintro (_ | _)
    · exact Prod.ext rfl (down_zero_not_top_and_center Q xl relativeMass).2
    · exact Prod.ext rfl ((hUpperBound7 Q guardedPhi).centeredTop.trans t0)
  · rintro (_ | _) hb w hw
    · have h := (non_top_direction_spec Q xl _ (down_zero_not_top_and_center Q xl relativeMass).1).2
      rw [(down_zero_not_top_and_center Q xl relativeMass).2] at h
      exact mono (hL 0 Q.zero _ _ _ _ h.1 h.2 ⟨Or.inr rfl, hb rfl, by simpa using (A.H j).thin⟩
        (one_sided_formula_of_germ A j hw) ln)
    · have h := top_direction_spec Q guardedPhi
      exact shared_interval_symm (mono (hL 0 Q.zero 1 w _ _ ⟨Or.inr rfl, one_ne_zero, by simpa using (A.H j).thin⟩
        (one_sided_formula_of_germ A j hw) (t0 ▸ h.1) (t0 ▸ h.2) ofFunction))
  · rintro ⟨x, d⟩
    by_cases e : d = (hUpperBound7 Q x).top
    · subst e
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := exists_upper_edge_of_larger_radius Q x h
        exact Or.inl ⟨e', Or.inl h'⟩
      · obtain rfl := real_translation_iff_imaginary_sum x h
        exact Or.inr (Or.inl ⟨true, by simp, rfl⟩)
    obtain ⟨s1, s2, hSumEstimate3⟩ := non_top_direction_spec Q x d e
    obtain ⟨a1, a2⟩ := (hUpperBound7 Q x).all d e
    by_cases hNonzero : (Q.Z ∩ openDisc ((hUpperBound7 Q x).center2 d) x.1.2).Nonempty
    swap
    · refine Or.inr (Or.inr (Or.inl (inward_bound_of_base_orders_zero A j base s2 hSumEstimate3 fun a ha => ?_)))
      have hi := supported_of_mem_ball_avoiding_zero x.2.2.2.1 a1 (fun h => hNonzero ⟨0, Q.zero, h⟩) ha
      exact ⟨hi, fun g hg => by_contra fun h => hNonzero ⟨a, hDataZ a hi ⟨g, hg, h⟩, ha⟩⟩
    rw [chooseDiscRepresentative, if_pos hNonzero] at s1
    have hz : (hUpperBound7 Q x).center2 d ∈ Q.Z := s1 ▸ (chosen_mem_of_nonempty hNonzero).1
    have inner : ¬ InOpenDiscOrAnnulus (A.c j) ((hUpperBound7 Q x).center2 d) → (∀ g ∈ Q.G, ¬ (‖A.c j‖ < ‖g‖ ∧ ‖g‖ < ‖x.1.2‖)) →
        A.c j ≠ 0 ∧ (⟨x, d⟩ : GridDirection Q) = ⟨xl, (hUpperBound7 Q xl).directionOfPoint 0⟩ := by
      intro hi hg
      have prodB : (hUpperBound7 Q x).center2 d = 0 := (Q.ok _ hz).resolve_left hi
      have x0 : x.1.1 = 0 := Q.center_eq_zero_of_norm_le_radius x (by simpa [prodB] using a1)
      obtain rfl := hLabelCoord x x0 ⟨by simpa [x0] using x.2.2.2.1.2.2.2, hg⟩
      rw [prodB] at a2
      exact ⟨fun h => hi ⟨by simp [prodB], Or.inl h⟩, by rw [← a2]⟩
    by_cases hb : ∃ g ∈ Q.G, ‖g‖ < ‖x.1.2‖
    · obtain ⟨g, hg, hn⟩ := Q.exists_lower_radius _ hb
      by_cases hc : ‖A.c j‖ < max ‖(hUpperBound7 Q x).center2 d‖ ‖g‖
      · rw [Q.inter_open_disc_eq_inter_closed_disc hz hn] at s1
        exact Or.inl ⟨⟨⟨(_, g), hz, hg, ⟨Q.ok _ hz, (Q.radius2 g hg).1, (Q.radius2 g hg).2, hc⟩, s1⟩, (hUpperBound7 Q _).top⟩,
          Or.inr ⟨rfl, hn, a1, a2⟩⟩
      · have h := inner (fun hi => hc (hi.2.elim (fun h => lt_max_of_lt_right (by simpa [h] using (Q.radius2 g hg).1))
          lt_max_of_lt_left)) fun g' h' h'' =>
            hn.2 g' h' ⟨((le_max_right _ _).trans (not_lt.1 hc)).trans_lt h''.1, h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
    · by_cases hi : InOpenDiscOrAnnulus (A.c j) ((hUpperBound7 Q x).center2 d)
      · exact Or.inr (Or.inr (Or.inr (hTransfer38 (hE _ hz _ _ s2 hSumEstimate3 hi hb))))
      · have h := inner hi fun g' h' h'' => hb ⟨g', h', h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
  · intro x
    induction hn : (Q.G.filter fun g => ‖x.1.2‖ < ‖g‖).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := exists_upper_edge_of_larger_radius Q x h
        refine (ih _ (hn ▸ Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩) e'.1 rfl).tail
          ⟨e'.2, _, Or.inr h'⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, h'.2.1.1.trans hg.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h'.2.1.1⟩))).2
      · obtain rfl := real_translation_iff_imaginary_sum x h
        exact Relation.ReflTransGen.refl
  · rintro e e' (h | h)
    · by_cases hc : A.c j ≠ 0 ∧ e.1.1.1 = 0
      · have h0 := rat_restricts_and_drop_nonpos_at_zero Q hc.1 e.1 hc.2 e.2 (by rw [h.1, (hUpperBound7 Q e.1).centeredTop, hc.2])
        exact Or.inr (Or.inr ⟨hc, ⟨hc.1, firstCoord2 e e' h hc.2⟩, h0.1, h0.2, true, h.1⟩)
      · exact Or.inr (Or.inl ⟨hc, h.1⟩)
    · by_cases hc : A.c j ≠ 0 ∧ e'.1.1.1 = 0
      · have h0 := rat_restricts_and_drop_nonpos_at_zero Q hc.1 e.1 (firstCoord2 e' e h hc.2) e.2
          ((upper_target_not_top_and_center Q h).2.trans hc.2)
        exact Or.inr (Or.inr ⟨⟨hc.1, firstCoord2 e' e h hc.2⟩, hc, h0.1, h0.2, false, by simpa [hc.2] using h.2.2.2⟩)
      · refine Or.inl ⟨hc, h.1, Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.trans h.2.1.1⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h.2.1.1⟩))).2
  · rintro (_ | _) hb
    · have h0 := rat_restricts_and_drop_nonpos_at_zero Q (hb rfl) xl relativeMass _ (down_zero_not_top_and_center Q xl relativeMass).2
      rw [(down_zero_not_top_and_center Q xl relativeMass).2] at h0
      exact Or.inr ⟨hb rfl, ⟨hb rfl, relativeMass⟩, h0.1, h0.2, false, rfl⟩
    · by_cases hc : A.c j = 0
      · exact Or.inl ⟨fun h => h.1 hc, rfl⟩
      · have h0 := rat_restricts_and_drop_nonpos_at_zero Q hc guardedPhi t0 _ ((hUpperBound7 Q guardedPhi).centeredTop.trans t0)
        rw [(hUpperBound7 Q guardedPhi).centeredTop.trans t0] at h0
        exact Or.inr ⟨hc, ⟨hc, t0⟩, h0.1, h0.2, true, rfl⟩
  · intro x _
    dsimp only
    rw [(hUpperBound7 Q x).centeredTop]
    exact (direction_compatible_and_drop_bounds A j (top_direction_spec Q x).1 (top_direction_spec Q x).2).2.2.2 rfl
  · intro g hg h hh a hi h0
    obtain ⟨h1, h2⟩ := inverse_gt_one_and_order_ne_zero _ ((A.H j).place a hi).1.1 g h h0
    obtain ⟨e, -, he⟩ := sum_abs_log_le_twice_height a (hDataZ a hi (h2.elim (fun h' => ⟨g, hg, h'⟩) fun h' => ⟨h, hh, h'⟩)) hi
    have h3 := not_le.1 fun h' => h1 ((he.2 _ (hq a g hg h hh)).2.1 h')
    rw [map_div₀] at h3
    refine ⟨e.1, e.2, not_le.1 fun h' => absurd h3 (not_lt.2 (div_le_one_of_le₀ h' zero_le'))⟩
  · intro a hi h
    obtain ⟨e, h1, h2⟩ := sum_abs_log_le_twice_height a (hDataZ a hi h) hi
    exact ⟨e, Prod.ext rfl h1, hTransfer38 h2⟩

theorem nonempty_chart_graph (A : SquareStepRayCover l D) (base : Set F) (T : A.I × K → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (ChartPiece A base T j) := by
  choose R hR hR' using fun a => exists_finite_break_radii A j a (T (j, a) ∪ Set.image2 (· / ·) base base)
    ((hT _).union (hb.image2 _ hb))
  have hDataZ := (finite_base_nonzero_order_centers A j base hb).insert 0
  obtain ⟨G, g1, g2, hComp10, hComp11⟩ := exists_finite_radius_representatives (A.c j) (A.H j).thin _
    ((hDataZ.biUnion fun a _ => hR a).union (hDataZ.image2 (· - ·) hDataZ))
  have ok : ∀ z ∈ insert 0 {a | InOpenDiscOrAnnulus (A.c j) a ∧ ∃ g ∈ base, secondaryOrder ((A.H j).u a g) ≠ 0},
      InOpenDiscOrAnnulus (A.c j) z ∨ z = 0 :=
    fun z hz => hz.elim Or.inr fun h => Or.inl h.1
  refine nonempty_chart_piece_of_grid ⟨_, G, hDataZ, Set.mem_insert _ _, ok, g1, g2, hComp10, fun z hz z' hz' hNonzero => hComp11 _
    (Or.inr (Set.mem_image2_of_mem hz hz')) (sub_ne_zero.2 hNonzero) ((norm_sub_le_max_norm_sub z 0 z').trans_lt (max_lt
      (by simpa using norm_center_lt_one (ok z hz)) (by simpa using norm_center_lt_one (ok z' hz'))))⟩ base T _
    (fun _ => Set.subset_union_left) (fun a g hg h hh => Or.inr (Set.mem_image2_of_mem hh hg))
    (fun a hi h => Or.inr ⟨hi, h⟩) ?_ ?_
  · intro a ha σ w' ρ w d1 s1 d2 s2 hn
    refine (hR' a σ w' d1 s1).1 ρ w d2 s2 hn.1 fun r hr h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := hComp11 r (Or.inl (Set.mem_biUnion ha hr))
      (norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h.1)) (h.2.trans_le h1)
    exact hn.2 g hg (e ▸ h)
  · intro a ha σ w' d1 s1 hi hn
    refine (hR' a σ w' d1 s1).2 hi fun r hr h0 => not_lt.1 fun h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := hComp11 r (Or.inl (Set.mem_biUnion ha hr)) h0 (h.trans_le h1)
    exact hn ⟨g, hg, e ▸ h⟩
end GrowthParametersOfFewOptimal

end RadiusTransitions

end ArithmeticCore.PadicCubicGrowth
