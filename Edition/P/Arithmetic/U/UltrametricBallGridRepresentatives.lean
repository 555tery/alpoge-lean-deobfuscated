/- Reading edition
Constructs a finite grid of admissible balls with canonical centers and proves
representative, adjacency, and extremal vertex properties using the ultrametric
inequality.
-/

import P.Arithmetic.D.DirectionalOrdersAndFiniteRadiusSets

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes Classical
namespace RadiusTransitions

section FinitePlaceValuationRings
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

theorem norm_sub_le_max_norm_sub (x y z : K) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem norm_le_max_norm_sub_norm (x y : K) : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using norm_sub_le_max_norm_sub x y 0

def choosePreferZero (S : Set K) : K := if 0 ∈ S then 0 else Classical.epsilon (· ∈ S)
def openDisc (b r : K) : Set K := {x | ‖x - b‖ < ‖r‖}
def closedDisc (b r : K) : Set K := {x | ‖x - b‖ ≤ ‖r‖}
def chooseDiscRepresentative (Z : Set K) (r b : K) : K := if (Z ∩ openDisc b r).Nonempty then choosePreferZero (Z ∩
    openDisc b r) else choosePreferZero (openDisc b r)

theorem chosen_mem_of_nonempty {S : Set K} (h : S.Nonempty) : choosePreferZero S ∈ S := by
  unfold choosePreferZero
  split_ifs with h0
  · exact h0
  · exact Classical.epsilon_spec h

theorem chosen_eq_zero_of_zero_mem {S : Set K} (h : 0 ∈ S) : choosePreferZero S = 0 := if_pos h

theorem open_disc_eq_of_norm_sub_lt {b b' r : K} (h : ‖b - b'‖ < ‖r‖) : openDisc b r = openDisc b' r := by
  ext x
  exact ⟨fun hx => (norm_sub_le_max_norm_sub x b b').trans_lt (max_lt hx h),
    fun hx => (norm_sub_le_max_norm_sub x b' b).trans_lt (max_lt hx (by rwa [norm_sub_rev]))⟩

theorem closed_ball_eq_of_dist_le {b b' r : K} (h : ‖b - b'‖ ≤ ‖r‖) : closedDisc b r = closedDisc b' r := by
  ext x
  exact ⟨fun hx => (norm_sub_le_max_norm_sub x b b').trans (max_le hx h),
    fun hx => (norm_sub_le_max_norm_sub x b' b).trans (max_le hx (by rwa [norm_sub_rev]))⟩

theorem center_mem_open_ball {b r : K} (h : r ≠ 0) : b ∈ openDisc b r := by simp [openDisc, h]

theorem center_mem_closed_ball (b r : K) : b ∈ closedDisc b r := by simp [closedDisc]

theorem choose_disc_representative_mem (Z : Set K) {r : K} (h : r ≠ 0) (b : K) : chooseDiscRepresentative Z r b ∈ openDisc b r := by
  unfold chooseDiscRepresentative
  split_ifs with h0
  · exact (chosen_mem_of_nonempty h0).2
  · exact chosen_mem_of_nonempty ⟨b, center_mem_open_ball h⟩

theorem norm_center_lt_one {c a : K} (h : InOpenDiscOrAnnulus c a ∨ a = 0) : ‖a‖ < 1 := h.elim (·.1) fun h => by simp [h]

theorem move {c a b r : K} (h : ‖c‖ < max ‖a‖ ‖r‖) (hb : ‖a - b‖ ≤ ‖r‖) : ‖c‖ < max ‖b‖ ‖r‖ :=
  h.trans_le (max_le ((norm_le_max_norm_sub_norm a b).trans (max_le (hb.trans (le_max_right _ _)) (le_max_left _ _))) (le_max_right _ _))

theorem supported_of_mem_ball_avoiding_zero {c a r b x : K} (h : AdmissibleRadius c a r) (hb : ‖b - a‖ ≤ ‖r‖)
    (h0 : 0 ∉ openDisc b r) (hx : x ∈ openDisc b r) :
    InOpenDiscOrAnnulus c x := by
  have hxa : ‖x - a‖ ≤ ‖r‖ := (norm_sub_le_max_norm_sub x b a).trans (max_le (le_of_lt hx) hb)
  have hr : ‖r‖ ≤ ‖x‖ := by
    by_contra hlt
    apply h0
    rw [← open_disc_eq_of_norm_sub_lt hx]
    simpa [openDisc] using hlt
  refine ⟨(norm_le_max_norm_sub_norm x a).trans_lt (max_lt (hxa.trans_lt h.2.2.1) (norm_center_lt_one h.1)), Or.inr ?_⟩
  have := move h.2.2.2 (b := x) (by rwa [norm_sub_rev])
  rwa [max_eq_left hr] at this

structure ExtendedGridPoint (c : K) where
  Z : Set K
  G : Finset K
  fin : Z.Finite
  zero : 0 ∈ Z
  ok : ∀ z ∈ Z, InOpenDiscOrAnnulus c z ∨ z = 0
  radius2 : ∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1
  inj : ∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g'
  hundred_le_lam : ∃ g ∈ G, ‖c‖ < ‖g‖
  dist : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ g ∈ G, ‖g‖ = ‖z - z'‖

variable {c : PadicAlgCl p} (Q : ExtendedGridPoint c)
def ExtendedGridPoint.V : Type := {q : K × K // q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ AdmissibleRadius c q.1 q.2 ∧
    choosePreferZero (Q.Z ∩ closedDisc q.1 q.2) = q.1}
def ExtendedGridPoint.ConsecutiveRadii (r r' : K) : Prop := ‖r‖ < ‖r'‖ ∧ ∀ g ∈ Q.G, ¬ (‖r‖ < ‖g‖ ∧ ‖g‖ < ‖r'‖)

theorem ExtendedGridPoint.finite_vertices : Finite Q.V :=
  ((Q.fin.prod Q.G.finite_toSet).subset fun _ h => ⟨h.1, h.2.1⟩ :
    {q : K × K | q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ AdmissibleRadius c q.1 q.2 ∧ choosePreferZero (Q.Z ∩ closedDisc q.1 q.2) =
        q.1}.Finite).to_subtype

theorem ExtendedGridPoint.exists_vertex_covering_center {z r : K} (hz : z ∈ Q.Z) (hr : r ∈ Q.G) (h : ‖c‖ < max ‖z‖ ‖r‖) :
    ∃ x : Q.V, x.1.2 = r ∧ ‖z - x.1.1‖ ≤ ‖r‖ := by
  have hm := chosen_mem_of_nonempty (S := Q.Z ∩ closedDisc z r) ⟨z, hz, center_mem_closed_ball z r⟩
  have hn : ‖z - choosePreferZero (Q.Z ∩ closedDisc z r)‖ ≤ ‖r‖ := by rw [norm_sub_rev]; exact hm.2
  exact ⟨⟨(choosePreferZero (Q.Z ∩ closedDisc z r), r), hm.1, hr, ⟨Q.ok _ hm.1, (Q.radius2 r hr).1, (Q.radius2 r hr).2, move h hn⟩,
    by rw [← closed_ball_eq_of_dist_le hn]⟩, rfl, hn⟩

theorem ExtendedGridPoint.center_eq_zero_of_norm_le_radius (x : Q.V) (h : ‖x.1.1‖ ≤ ‖x.1.2‖) : x.1.1 = 0 :=
  x.2.2.2.2.symm.trans (chosen_eq_zero_of_zero_mem ⟨Q.zero, by simpa [closedDisc] using h⟩)

theorem ExtendedGridPoint.inter_open_disc_eq_inter_closed_disc {a r r' : K} (ha : a ∈ Q.Z) (h :
    Q.ConsecutiveRadii r r') : Q.Z ∩ openDisc a r' = Q.Z ∩ closedDisc a r := by
  ext z
  refine and_congr_right fun hz => ⟨fun h1 => ?_, fun h1 => lt_of_le_of_lt h1 h.1⟩
  by_contra h2
  have h3 : ‖r‖ < ‖z - a‖ := not_le.1 h2
  obtain ⟨g, hg, e⟩ := Q.dist z hz a ha (by rintro rfl; simp at h3; exact absurd h3 (not_lt.2 (norm_nonneg _)))
  exact h.2 g hg ⟨e ▸ h3, e ▸ h1⟩

theorem ExtendedGridPoint.representative_at_next_radius (x : Q.V) {r' : K} (h : Q.ConsecutiveRadii x.1.2 r') :
    chooseDiscRepresentative Q.Z r' x.1.1 = x.1.1 := by
  unfold chooseDiscRepresentative
  rw [Q.inter_open_disc_eq_inter_closed_disc x.2.1 h, if_pos ⟨_, x.2.1, center_mem_closed_ball _ _⟩, x.2.2.2.2]

theorem ExtendedGridPoint.representative_close_and_supported (x : Q.V) (b : K) (hb : ‖b - x.1.1‖ ≤ ‖x.1.2‖) :
    ‖chooseDiscRepresentative Q.Z x.1.2 b - b‖ < ‖x.1.2‖ ∧ (InOpenDiscOrAnnulus c (chooseDiscRepresentative Q.Z x.1.2 b) ∨
        chooseDiscRepresentative Q.Z x.1.2 b = 0) := by
  have hm := choose_disc_representative_mem Q.Z x.2.2.2.1.2.1 b
  refine ⟨hm, ?_⟩
  by_cases h0 : (Q.Z ∩ openDisc b x.1.2).Nonempty
  · rw [chooseDiscRepresentative, if_pos h0]; exact Q.ok _ (chosen_mem_of_nonempty h0).1
  · exact Or.inl (supported_of_mem_ball_avoiding_zero x.2.2.2.1 hb (fun h => h0 ⟨0, Q.zero, h⟩) hm)

theorem ExtendedGridPoint.exists_next_radius (t : K) (h : ∃ g ∈ Q.G, ‖t‖ < ‖g‖) : ∃ g ∈ Q.G, Q.ConsecutiveRadii t g := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖t‖ < ‖g‖).exists_min_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.2 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.1⟩)))⟩

theorem ExtendedGridPoint.exists_lower_radius (t : K) (h : ∃ g ∈ Q.G, ‖g‖ < ‖t‖) : ∃ g ∈ Q.G, Q.ConsecutiveRadii g t := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖g‖ < ‖t‖).exists_max_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.1 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.2⟩)))⟩

theorem ExtendedGridPoint.top : ∃ x : Q.V, x.1.1 = 0 ∧ Q.ConsecutiveRadii x.1.2 1 ∧ ∀ y : Q.V, (¬ ∃ g ∈ Q.G, ‖y.1.2‖ < ‖g‖) → y = x := by
  obtain ⟨hStepAux5, h0, hc⟩ := Q.hundred_le_lam
  obtain ⟨g, hg, hn⟩ := Q.exists_lower_radius 1 ⟨hStepAux5, h0, by simpa using (Q.radius2 hStepAux5 h0).2⟩
  have hle : ∀ g' ∈ Q.G, ‖g'‖ ≤ ‖g‖ := fun g' h' =>
    not_lt.1 fun h => hn.2 g' h' ⟨h, by simpa using (Q.radius2 g' h').2⟩
  have key : ∀ y : Q.V, y.1.2 = g → y.1.1 = 0 := fun y e => by
    by_contra hNonzero
    obtain ⟨g', h', e'⟩ := Q.dist _ y.2.1 0 Q.zero hNonzero
    exact hNonzero (Q.center_eq_zero_of_norm_le_radius y (by rw [e]; simpa [e'] using hle g' h'))
  obtain ⟨x, e, -⟩ := Q.exists_vertex_covering_center Q.zero hg (lt_max_of_lt_right (hc.trans_le (hle hStepAux5 h0)))
  refine ⟨x, key x e, e ▸ hn, fun y hy => ?_⟩
  have e' : y.1.2 = g := Q.inj _ y.2.2.1 _ hg (le_antisymm (hle _ y.2.2.1) (not_lt.1 fun h => hy ⟨g, hg, h⟩))
  exact Subtype.ext (Prod.ext ((key y e').trans (key x e).symm) (e'.trans e.symm))

theorem ExtendedGridPoint.low : ∃ x : Q.V, x.1.1 = 0 ∧ Q.ConsecutiveRadii c x.1.2 ∧ ∀ y : Q.V, y.1.1 = 0 →
    Q.ConsecutiveRadii c y.1.2 → y = x := by
  obtain ⟨g, hg, hn⟩ := Q.exists_next_radius c Q.hundred_le_lam
  obtain ⟨x, e, hx⟩ := Q.exists_vertex_covering_center Q.zero hg (lt_max_of_lt_right hn.1)
  have x0 : x.1.1 = 0 := Q.center_eq_zero_of_norm_le_radius x (by rw [e]; simpa using hx)
  refine ⟨x, x0, e ▸ hn, fun y hyPos hy => Subtype.ext (Prod.ext (hyPos.trans x0.symm) ?_)⟩
  rw [e]
  exact Q.inj _ y.2.2.1 _ hg (le_antisymm (not_lt.1 fun h => hy.2 g hg ⟨hn.1, h⟩)
    (not_lt.1 fun h => hn.2 _ y.2.2.1 ⟨hy.1, h⟩))
end FinitePlaceValuationRings

theorem inverse_gt_one_and_order_ne_zero {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, size2 (u g) = 0) (g h : F)
    (h0 : 0 < secondaryOrder (u (g / h))) : ¬ u (h / g) ≤ 1 ∧ (secondaryOrder (u g) ≠ 0 ∨ secondaryOrder (u h) ≠ 0) := by
  have hNonzero : u (g / h) ≠ 0 := fun e => by simp [e, secondaryOrder] at h0
  have hg : u g ≠ 0 := fun e => hNonzero (by simp [e])
  have hh : u h ≠ 0 := fun e => hNonzero (by simp [e])
  have l1 := hu g
  have routing_lower_bound := hu h
  rw [map_div₀] at h0 ⊢
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 hg
  obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.1 hh
  rw [← hx] at l1 h0 ⊢
  rw [← hy] at routing_lower_bound h0 ⊢
  rw [← WithZero.coe_div] at h0 ⊢
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at l1 routing_lower_bound h0 ⊢
  have e : (ofLex (Multiplicative.toAdd (x / y))).2 =
      (ofLex (Multiplicative.toAdd x)).2 - (ofLex (Multiplicative.toAdd y)).2 := rfl
  refine ⟨fun hle => ?_, by omega⟩
  rw [← WithZero.coe_one, WithZero.coe_le_coe, div_le_one'] at hle
  have := (Prod.Lex.le_iff (x := Multiplicative.toAdd y) (y := Multiplicative.toAdd x)).1 hle
  rw [l1, routing_lower_bound] at this
  rcases this with h | h
  · exact lt_irrefl _ h
  · omega

end RadiusTransitions

end ArithmeticCore.PadicCubicGrowth
