/- Reading edition
Uses a pairing involution and mask support conditions to characterize consistency of
encoded assignments and tagged slots by equality across paired indices.
-/

module

public import P.Auxiliary.H.HeightTransferWithPairedFlags

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev MaskIndex (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev squareCoords (x : ℕ) := Bool × Fin (x + 2)
abbrev CombinedMaskIndex (x : ℕ) := MaskIndex x ⊕ squareCoords x
abbrev MaskAssignmentIndex (x w : ℕ) := CombinedMaskIndex x ⊕ MaskIndex x × Fin w
abbrev FourVertexGadgets (x w : ℕ) := Bool → (MaskAssignmentIndex x w ⊕ (BlockCoordinate x w ⊕ TaggedSlotIndex
    x w) ⊕ Bool × BlockCoordinate x w → F) → LaurentPoly
abbrev MaskPayloadIndex (J T : Type) (x w : ℕ) := (J × TransferRowIndex (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev SlotFactorFamily (J CodeBit T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ CodeBit) ⊕ J × BlockCoordinate c w) ⊕ MaskPayloadIndex J T x w → F) → LaurentPoly

variable {x w : ℕ} {J CodeBit T L : Type} [Fintype J] [Fintype CodeBit] [Fintype T] [Fintype L]
  (A : FourVertexGadgets x w) (paddedTensor : SlotFactorFamily J CodeBit T x w) (intervalProjection2 :
      CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w) (c : J → Bool ⊕ CodeBit → F)

def equalHalvesIndicator (t : Bool × L → F) : LaurentPoly := indicator2 (∀ k, t (false, k) = t (true, k))
def replaceActivityBit (b : J → F) (p : J × (Bool ⊕ CodeBit)) : F := p.2.elim (cond · (b p.1)
    (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def pairConsistencyInput (u : J → MaskAssignmentIndex x w → F) (o : Option (MaskIndex x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend intervalProjection2 (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def squareInterp (c : Bool ⊕ CodeBit → F) (u : MaskAssignmentIndex x w → F) (σ : TaggedSlotIndex x w →
    F) (y : BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) : LaurentPoly :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * equalHalvesIndicator t
  else indicator2 (u = 0 ∧ σ = 0) * equalHalvesIndicator t
def translateWitt (m : J → CombinedMaskIndex x → F) (σ : J → TaggedSlotIndex x w → F) (κ : squareCoords x) (y :
    MaskPayloadIndex J T x w → F) : LaurentPoly :=
  paddedTensor κ.2 (Sum.elim (Sum.elim (replaceActivityBit c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def partner2 : J → J := (inv2 c).choose
def DegreeCompatible (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def HasSparseSupport : Prop := ∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ hWitness a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * hWitness a
def TrueBranchIndependent : Prop := ∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def AdmissibleMask (act : F) (m : CombinedMaskIndex x → F) : Prop := (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  hWitness (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * hWitness fun r => m (.inl r)

lemma ne_one_iff_eq_zero {a : F} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma chosen_pairing_is_involution (h : hasOppositePairs c) : isPairingInvolution c (partner2 c) := (inv2 c).choose_spec h

variable {A c} {π : J → J}
lemma pairing_involution_side_properties (h : isPairingInvolution c π) (j) : π (π j) = j ∧ (π j = j →
    DegreeCompatible c j) ∧ (π j ≠ j → (DegreeCompatible c (π j) ↔ ¬ DegreeCompatible c j)) := by
  have := h j; have := h (π j); have := @ne_one_iff_eq_zero _ (c j (.inl false)); have := @ne_one_iff_eq_zero _ (c (π j) (.inl false))
  grind [DegreeCompatible]
lemma paired_activity_and_side_bits (h : isPairingInvolution c π) {j} (n : π j ≠ j) (a : DegreeCompatible c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have := h j; have := h (π j); grind [DegreeCompatible]
lemma fixed_point_inactive (h : isPairingInvolution c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := fun o => ((h j).2.2 o).1 (by rw [n])
lemma paired_index_active (h : isPairingInvolution c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma pairing_after_activity_replacement (h : isPairingInvolution c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 →
    b j = 0) ∧ b j = b (π j)) :
    hasOppositePairs (fun j k => replaceActivityBit c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, sameActiveKey (fun j k =>
        replaceActivityBit c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k :=
  h.sub2 _ (fun i m => ⟨not_not.1 fun o => ne_one_iff_eq_zero.2 ((a i).1 o) m, (a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
lemma same_key_eq_iff_paired_eq (h : isPairingInvolution c π) (y : J → L → F) :
    (∀ i j, sameActiveKey c i j → ∀ k, y i k = y j k) ↔ ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k :=
  (h.sub2 c (fun _ a => ⟨a, paired_index_active h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y

lemma supportFunction (h1 : HasSparseSupport A) {c : Bool ⊕ CodeBit → F} {u σ y t} (h : squareInterp A c u σ y t ≠ 0) :
    AdmissibleMask (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  have k := fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold squareInterp at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·), (k _ h).2.2⟩, (k _ h).1, (k _ h).2.1⟩
  · have k := k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·), k.2.2⟩, k.1, k.2.1⟩
  · obtain ⟨rfl, rfl⟩ := of_indicator_ne_zero (left_ne_zero_of_mul h)
    simp [AdmissibleMask, wt, hWitness, funext_iff]

lemma prod_pair_consistency_indicators {u : J → MaskAssignmentIndex x w → F} (z : ∀ j,
    AdmissibleMask (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, pairConsistencyIndicator (pairConsistencyInput intervalProjection2 em c u o) = indicator2 (hasOppositePairs c ∧
        ∀ j, u j = u (partner2 c j)) := by
  simp only [pairConsistencyIndicator, prod_boolIndicator, Option.forall]
  refine bool_indicator_congr (and_assoc.trans (and_congr (by simp only [hasOppositePairs, sameActiveKey,
      pairConsistencyInput, Sum.elim_inl, Sum.elim_inr, extend_zero_eq_iff]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h := chosen_pairing_is_involution c v
  generalize partner2 c = π at h
  have k := fun o a => h.sub2 (V := Fin w) (fun j k => pairConsistencyInput intervalProjection2 em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => extend_zero_eq_iff intervalProjection2 (fun k => c i (.inr k)) fun k => c j (.inr k)
  have hLeftRelation : (∀ i j, sameActiveKey (fun j k => pairConsistencyInput intervalProjection2 em c u none (j, .inl k)) i j →
      ∀ k, pairConsistencyInput intervalProjection2 em c u none (i, .inr k) =
          pairConsistencyInput intervalProjection2 em c u none (j, .inr k)) ↔
      ∀ i k, u i (.inl k) = u (π i) (.inl k) := by
    refine ((k none fun i a => ⟨a, paired_index_active h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_, fun e _ => ?_⟩)
    · by_cases a : c i (.inl true) = 1
      exacts [(extend_zero_eq_iff em _ _).1 (e a), by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (extend_zero_eq_iff em _ _).2 e
  rw [hLeftRelation]
  have hLeftInvariant := fun (e : ∀ i k, u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => ne_one_iff_eq_zero.2 (congrFun ((z i).1.1 o) (.inl r)) a, (e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e, H⟩ i => funext ?_, fun H => ?_⟩
  · rintro (q | ⟨r, q⟩)
    · exact e i q
    by_cases a : u i (.inl (.inl r)) = 1
    · exact ((hLeftInvariant e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (ne_one_iff_eq_zero.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (ne_one_iff_eq_zero.1 a))).symm
  · have e : ∀ i k, u i (.inl k) = u (π i) (.inl k) := fun i k => congrFun (H i) _
    exact ⟨e, fun r => ⟨(hLeftInvariant e r).1, ((hLeftInvariant e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩

lemma slot_mask_pairing_consistency (h : isPairingInvolution c π) {m : J → CombinedMaskIndex x → F} (z : ∀ j,
    AdmissibleMask (c j (.inl true)) (m j)) (e : ∀ j, m j = m (π j))
    (κ : squareCoords x) : hasOppositePairs (fun j k => replaceActivityBit c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, sameActiveKey (fun j k => replaceActivityBit c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  pairing_after_activity_replacement h fun j => ⟨fun o => congrFun ((z j).1 o) _, congrFun (e j) _⟩

lemma paired_slots_eq_iff_same_key_eq (h : isPairingInvolution c π) {m : J → CombinedMaskIndex x → F} {σ : J →
    TaggedSlotIndex x w → F} (z : ∀ j, AdmissibleMask (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔ ∀ κ : squareCoords x, ∀ i j, sameActiveKey (fun j k => replaceActivityBit c (fun j =>
        m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  have k := fun κ : squareCoords x => (slot_mask_pairing_consistency (L := BlockCoordinate κ.2 w) h z e κ).2 fun j k =>
      σ j (κ.1, ⟨κ.2, k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _, fun H i => funext fun p => ?_⟩
  by_cases a : m i (.inr (p.1, p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (ne_one_iff_eq_zero.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (ne_one_iff_eq_zero.1 a))).symm

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
