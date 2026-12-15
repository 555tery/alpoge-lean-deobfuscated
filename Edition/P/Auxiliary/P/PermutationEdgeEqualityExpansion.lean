/- Reading edition
Replaces equality constraints along permutation edges by sums over shared auxiliary
values, proving uniqueness of active endpoint occurrences and bounds on the added
variables and factors.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFramework

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace PermutationEdgeExpansion
variable {D X Λ C ExtraInput W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option ExtraInput)) (op : X → C → (Λ → W) → LaurentPoly)

def inverseEndpoint (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma inverse_endpoint_endpoint (k : D) (b : Bool) (o : X) : inverseEndpoint π k b (normalize_permutation_endpoints π k b o) =
    o := by cases b <;> simp [inverseEndpoint, normalize_permutation_endpoints]
lemma endpoint_inverse_endpoint (k : D) (b : Bool) (v : X) : normalize_permutation_endpoints π k b
    (inverseEndpoint π k b v) = v := by cases b <;> simp [inverseEndpoint, normalize_permutation_endpoints]

def edgeSlotState (ExtraInput : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (ExtraInput ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, inverseEndpoint π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def edgeEqualityFactor (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → LaurentPoly :=
  if i.2.2 < t then fun w => indicator2 (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def extendedSlotState (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (ExtraInput ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => edgeSlotState π ExtraInput v i (m i.1 (inverseEndpoint π i.1 i.2.1 v))
def extendedLocalFactor (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → LaurentPoly :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => edgeEqualityFactor cl W i (m i.1 (inverseEndpoint π i.1 i.2.1 v))

lemma lookup_tag_iff (v i) (t : D × X × Fin z) (b : Bool) : extendedSlotState π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (normalize_permutation_endpoints π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [extendedSlotState, edgeSlotState, inverse_endpoint_endpoint, h]⟩
  rcases i with i | i
  · simp [extendedSlotState] at h
  · simp only [extendedSlotState, edgeSlotState, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [endpoint_inverse_endpoint]⟩

lemma edge_absent_iff_inactive (t : D × X × Fin z) :
    (∀ b v i, extendedSlotState π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((lookup_tag_iff ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((lookup_tag_iff ..).1 e).1⟩

lemma edge_unique_endpoints_or_absent (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), extendedSlotState π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, extendedSlotState π m st v i ≠ some (some (.inr (t, b))) := by
  rw [edge_absent_iff_inactive]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (lookup_tag_iff ..).2 ⟨h, rfl⟩, fun p hp => ((lookup_tag_iff ..).1 hp).2⟩

lemma original_slot_unique {o : ExtraInput} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), extendedSlotState π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [extendedSlotState] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [extendedSlotState] using hq)
    rfl
  · simp [extendedSlotState, edgeSlotState] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma active_endpoint_count_le : ∑ v, o097893 (fun i : D × Bool × Fin z =>
    i.2.2 < m i.1 (inverseEndpoint π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [count_prod2]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (inverseEndpoint π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [count_eq_card_filter, Fin.card_filter_val_lt]; exact min_le_right ..

lemma extended_state_factor_count_le : o097893 (fun p : X × _ => extendedSlotState (z := z) π m st p.1 p.2 ≠ none) +
    o097893 (fun p : X × _ => extendedLocalFactor π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := active_endpoint_count_le (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)))).trans (by omega))
  simp only [count_prod2 (α := X), count_sum2, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (count_mono2 (by simp [extendedSlotState]))
    (count_mono2 fun j => mt fun e => ?_)) (add_le_add (count_mono2 (by simp [extendedSlotState, edgeSlotState])) (count_mono2 fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [extendedLocalFactor, Sum.elim_inl, e]
  rfl

lemma edge_slot_count_le : o097893 (fun p : X × _ => ∃ t, extendedSlotState (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (active_endpoint_count_le (z := z) π m)
  simp only [count_prod2 (α := X), count_sum2]
  exact sum_le_sum fun v _ => (add_le_add ((count_mono2 (by simp [extendedSlotState])).trans_eq count_false) le_rfl).trans
    ((zero_add _).trans_le (count_mono2 (by simp +contextual [extendedSlotState, edgeSlotState])))

variable [Fintype W] [Zero W]
lemma gradedPiece (x : ExtraInput → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, indicator2 (∀ i, IsSaturated2 (Sum.elim x fun t => y t.1) (extendedSlotState π m st v i) (w i)) * ∏ c,
        extendedLocalFactor π cl m op v c w =
      ∑ w, indicator2 (∀ i, IsSaturated2 x (st v i) (w i)) * (∏ c, op v c w) *
        indicator2 (∀ k b (j : Fin z), j < m k (inverseEndpoint π k b v) → w (cl k b j) = y (k, inverseEndpoint π k b v, j)) := by
  have e1 : ∀ s w, IsSaturated2 (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ IsSaturated2 x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, IsSaturated2 (Sum.elim x fun t : _ × Bool => y t.1) (edgeSlotState π ExtraInput v i t) w ↔
      w = if i.2.2 < t then y (i.1, inverseEndpoint π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold edgeSlotState
    split_ifs <;> rfl
  rw [sum_sum_type_fun]
  refine sum_congr rfl fun w _ => ?_
  have hIndicatorSum : ∀ (g : D × Bool × Fin z → W) (f : _ → LaurentPoly), ∑ u : _ → W, indicator2 (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, sum_indicator_eq_mul_right]
  simp only [Sum.forall, extendedSlotState, extendedLocalFactor, Sum.elim_inl, Sum.elim_inr, e1, e2,
      ← indicator_mul, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, hIndicatorSum]
  refine congrArg _ (congrArg _ ?_)
  rw [bool_indicator_congr (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (inverseEndpoint π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, inverseEndpoint π i.1 i.2.1 v, i.2.2)) (by simp), ← prod_boolIndicator]
  refine prod_congr rfl fun i _ => ?_
  unfold edgeEqualityFactor
  split_ifs with e <;> simp [e]

lemma sum_shared_values_eq_edge_indicator (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (indicator2 ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (inverseEndpoint π k b v) → a v (cl k b j) = y (k, inverseEndpoint π k b v, j)) : LaurentPoly) =
      indicator2 (∀ k o (j : Fin z), j < m k o → a (normalize_permutation_endpoints π k false o) (cl k false j) =
          a (normalize_permutation_endpoints π k true o) (cl k true j)) := by
  refine sum_indicator_unique (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (normalize_permutation_endpoints π k b o) k b j (by rwa [inverse_endpoint_endpoint])
    rw [k, k, inverse_endpoint_endpoint, inverse_endpoint_endpoint]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [endpoint_inverse_endpoint] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma value2 (x : ExtraInput → W) :
    ∑ a : X → Λ → W, (∏ v, indicator2 (∀ i, IsSaturated2 x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      indicator2 (∀ k o (j : Fin z), j < m k o → a (normalize_permutation_endpoints π k false o) (cl k false j) =
          a (normalize_permutation_endpoints π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, indicator2 (∀ t, (∀ b v i, extendedSlotState π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, indicator2 (∀ i, IsSaturated2 (Sum.elim x fun t => y t.1) (extendedSlotState π m st v i) (w i)) *
        ∏ c, extendedLocalFactor π cl m op v c w := by
  simp only [gradedPiece, edge_absent_iff_inactive, ← sum_prod_pi, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_shared_values_eq_edge_indicator, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => indicator2 _), prod_boolIndicator, mul_left_comm, indicator_mul]

end PermutationEdgeExpansion

lemma scaled_sum_le_of_sum_sq_le {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have hMassLe : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at hMassLe
  exact_mod_cast hMassLe

lemma CoordPolynomial.of_power_of_two_bounds {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : CoordPolynomial m S ν)
    (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    IsSmallEncodable e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @of_size_le Val.empty2 _ _ _ _ c h2⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
