/- Reading edition
Factors the consistency constraints of a labeled tensor and combines local box
representations with norm estimates to represent the paired product.
-/

module

public import P.Auxiliary.P.PairedRowSplitGadgets

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : GadgetParams} {J CodeBit T : Type} [Fintype J] [Fintype CodeBit] [Fintype T]
  (A : FourVertexGadgets x w) (paddedTensor : SlotFactorFamily J CodeBit T x w) (intervalProjection2 :
      CodeBit ↪ T) (em : CombinedMaskIndex x ↪ Fin w) (c : J → Bool ⊕ CodeBit → F)
  (y : J → BlockCoordinate x w → F) (t : J → Bool × BlockCoordinate x w → F)

def localFactorProduct (u : J → MaskAssignmentIndex x w → F) (σ : J → TaggedSlotIndex x w → F) : LaurentPoly :=
    ∏ j, squareInterp A (c j) (u j) (σ j) (y j) (t j)
def taggedFactorProduct (u : J → MaskAssignmentIndex x w → F) (σ : J → TaggedSlotIndex x w → F) (Y : squareCoords x →
    MaskPayloadIndex J T x w → F) : LaurentPoly :=
  localFactorProduct A c y t u σ * ∏ κ, translateWitt paddedTensor c (fun j k => u j (.inl k)) σ κ (Y κ)
def SupportedOnSelector (u : J → MaskAssignmentIndex x w → F) (Y : squareCoords x → MaskPayloadIndex J T x w →
    F) : LaurentPoly := (∏ o, pairConsistencyIndicator (pairConsistencyInput intervalProjection2 em c u o)) * ∏ κ,
    pairConsistencyIndicator (Y κ)
def HasLocalBoxRepresentations (D i : ℕ) (p : GadgetParams) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ CodeBit) → F),
  hasOppositePairs (fun j k => c (j, k)) → batchedBoxRep D i p u m
    (fun z : J × BlockCoordinate κ w → F => indicator2 (∀ a b, sameActiveKey (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => paddedTensor κ (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) fun _ y => pairedFlagCount y

variable {A c y t}
lemma constraints_of_product_ne_zero (h1 : HasSparseSupport A) {u σ} (h : localFactorProduct A c y t u σ ≠ 0) (j : J) :
    AdmissibleMask (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  supportFunction h1 (prod_ne_zero_iff.1 h j (mem_univ _))

lemma labeled_tensor_consistency_factor (h1 : HasSparseSupport A) (u σ Y) :
    taggedFactorProduct A paddedTensor c y t u σ Y * SupportedOnSelector intervalProjection2 em c u Y =
    indicator2 (hasOppositePairs c ∧ ∀ j, u j = u (partner2 c j)) * localFactorProduct A c y t u σ *
      ∏ κ, translateWitt paddedTensor c (fun j k => u j (.inl k)) σ κ (Y κ) * pairConsistencyIndicator (Y κ) := by
  by_cases z : localFactorProduct A c y t u σ = 0
  · simp [taggedFactorProduct, z]
  rw [taggedFactorProduct, SupportedOnSelector, prod_pair_consistency_indicators intervalProjection2 em fun j =>
      ⟨(constraints_of_product_ne_zero h1 z j).1, (constraints_of_product_ne_zero h1 z j).2.1⟩, prod_mul_distrib]
  ring

lemma norm_mul_indicator_le {a : LaurentPoly} {r : ℝ} (h : norm2 D a ≤ r) (q : Prop) : norm2 D (a * indicator2 q) ≤ r :=
  norm_mul_le2.trans ((mul_le_of_le_one_right (normOf_nonneg ..) (norm_indicator_le_one q)).trans h)
lemma norm_prod_le_pow {I : Type} [Fintype I] {f : I → LaurentPoly} {n : ℕ} (h : ∀ j, norm2 D (f j) ≤ 2 ^ n) :
    norm2 D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  (norm_prod_le ..).trans ((prod_le_prod₀ (fun _ _ => normOf_nonneg ..) fun j _ => h j).trans_eq (by
    rw [prod_const, card_univ, ← pow_mul, mul_comm]))

lemma product_range_and_norm_bound (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    VarsInRange i (i + 1) (localFactorProduct A c y t u σ) ∧ norm2 D (localFactorProduct A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨VarsInRange.abelianProd fun j _ => ?_, norm_prod_le_pow fun j => ?_⟩ <;> unfold squareInterp equalHalvesIndicator <;> split_ifs
  exacts [(hA ..).1, (hA ..).1.mul (IsSign.indicator2 _).f670928, (IsSign.indicator2 _).f670928.mul
      (IsSign.indicator2 _).f670928, (hA ..).2,
    norm_mul_indicator_le (hA ..).2 _, norm_mul_indicator_le ((norm_indicator_le_one _).trans (one_le_pow₀ one_le_two)) _]

lemma paired_product_batched_box_rep (h1 : HasSparseSupport A) (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : HasLocalBoxRepresentations paddedTensor D (i + 1) p u m) (U : J → MaskAssignmentIndex x w → F) (σ : J →
        TaggedSlotIndex x w → F) :
    batchedBoxRep D (i + 1) p (card (squareCoords x) * u) (card J * (2 * s) + card (squareCoords x) * m)
      (fun _ : Unit => indicator2 (hasOppositePairs c ∧ ∀ j, U j = U (partner2 c j)) * localFactorProduct A c y t U σ *
          indicator2 (∀ j, σ j = σ (partner2 c j)))
      (fun _ (Y : squareCoords x → MaskPayloadIndex J T x w → F) => indicator2 (hasOppositePairs c ∧
          ∀ j, U j = U (partner2 c j)) * localFactorProduct A c y t U σ *
        ∏ κ, translateWitt paddedTensor c (fun j k => U j (.inl k)) σ κ (Y κ) * pairConsistencyIndicator
            (Y κ)) fun _ Y b => ∑ κ, pairedFlagCount (Y κ) b := by
  by_cases z : indicator2 (hasOppositePairs c ∧ ∀ j, U j = U (partner2 c j)) * localFactorProduct A c y t U σ = 0
  · exact batched_box_rep_of_zero (fun _ => by rw [z, zero_mul]) fun _ _ => by rw [z, zero_mul]
  obtain ⟨factor, e⟩ := of_indicator_ne_zero (left_ne_zero_of_mul z)
  have z := constraints_of_product_ne_zero h1 (right_ne_zero_of_mul z)
  have h := chosen_pairing_is_involution c factor
  have e' : ∀ j, (fun k => U j (.inl k)) = fun k => U (partner2 c j) (.inl k) := fun j => by rw [← e j]
  have k := batchedBoxRep.abelianProd fun κ : squareCoords x => batched_box_rep_at
    (h3 κ.2 _ (slot_mask_pairing_consistency (L := Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)
  refine (batched_box_rep_mul_left k (fun _ => indicator2 (hasOppositePairs c ∧ ∀ j, U j = U (partner2 c j)) *
      localFactorProduct A c y t U σ)
    (fun _ => (IsSign.indicator2 _).f670928.mul ((product_range_and_norm_bound hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (localFactorProduct A c y t U σ) _ ▸ norm_mul_indicator_le (product_range_and_norm_bound
        hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prod_boolIndicator, paired_slots_eq_iff_same_key_eq h (fun j => (z j).1) (fun j => (z j).2.2) e']

lemma labeled_tensor_batched_box_rep (h1 : HasSparseSupport A) (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : HasLocalBoxRepresentations paddedTensor D (i + 1) p u m) (v : J → MaskAssignmentIndex x w ⊕ TaggedSlotIndex x w → F) :
    batchedBoxRep D (i + 1) p (card (squareCoords x) * u) (card J * (2 * s) + card (squareCoords x) * m) (fun _ : Unit =>
        pairedRowProduct A c y t v)
      (fun _ Y => taggedFactorProduct A paddedTensor c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        SupportedOnSelector intervalProjection2 em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, pairedFlagCount (Y κ) b := by
  have e : pairedRowProduct A c y t v = indicator2 (hasOppositePairs c ∧ ∀ j, (fun k => v j (.inl k)) = fun k =>
      v (partner2 c j) (.inl k)) *
      localFactorProduct A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      indicator2 (∀ j, (fun k => v j (.inr k)) = fun k => v (partner2 c j) (.inr k)) := by
    rw [mul_right_comm, indicator_mul, pairedRowProduct, ← mul_assoc, indicator_mul]
    refine congrArg (· * _) (bool_indicator_congr ?_)
    simp only [funext_iff, Sum.forall (α := MaskAssignmentIndex x w), forall_and, and_assoc]
  simp only [e, labeled_tensor_consistency_factor paddedTensor intervalProjection2 em h1]
  exact paired_product_batched_box_rep paddedTensor h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
