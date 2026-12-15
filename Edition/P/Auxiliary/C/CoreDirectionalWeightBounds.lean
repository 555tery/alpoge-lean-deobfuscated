/- Reading edition
Combines weight bounds for inactive rows, paired active rows and translated factors to
bound the core sum in each Boolean direction.
-/

module

public import P.Auxiliary.L.LabeledTensorBoxRepresentation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J CodeBit T : Type} [Fintype J] [Fintype CodeBit] [Fintype T]
  (A : FourVertexGadgets x w) (paddedTensor : SlotFactorFamily J CodeBit T x w) (c : J → Bool ⊕ CodeBit → F)

abbrev BaseInputIndex (J CodeBit : Type) (x w : ℕ) := J × ((Bool ⊕ CodeBit) ⊕ BlockCoordinate x w) ⊕ Bool × J × BlockCoordinate x w
def HasPairedWeightBound : Prop := ∀ h a m,
  CutOutInWeight2 (Sum.elim (fun q : Bool × (BlockCoordinate x w ⊕ TaggedSlotIndex x w) => q.2.elim (fun _ =>
      false) fun r => !q.1 && r.1 == h)
          fun q : Bool × BlockCoordinate x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def auxiliary_structure_of_components (x w : ℕ) (α : J × TransferRowIndex (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def HasTranslatedWeightBound (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ CodeBit) →
    F), hasOppositePairs (fun j k => c (j, k)) →
  ∀ α : J × TransferRowIndex (x + 1) → F, CutOutInWeight2 (fun r : J × BlockCoordinate κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + auxiliary_structure_of_components x w α)
    fun z => ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) * (paddedTensor κ (Sum.elim (Sum.elim c z) y) *
        pairConsistencyIndicator y)
def Core (m : J → CombinedMaskIndex x → F) (α : squareCoords x → J × TransferRowIndex (x + 1) →
    F) (z : BaseInputIndex J CodeBit x w → F) : LaurentPoly :=
  ∑ σ : J × TaggedSlotIndex x w → F, (∑ θ : J → MaskIndex x × Fin w → F, indicator2 (∀ j, θ j = θ (partner2 c j)) *
    localFactorProduct A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j => Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, indicator2 (∀ j, Y (j, .inl (.inl true)) = α κ j) * (translateWitt paddedTensor c m (fun j q =>
        σ (j, q)) κ Y * pairConsistencyIndicator Y)

lemma cut_out_block_equality {Λ : Type} (sd : Λ → Bool) (r : Bool × BlockCoordinate x w →
    Λ) : CutOutInWeight2 sd (x * w) fun z => equalHalvesIndicator fun q => z (r q) :=
  ((CutOutInWeight2.abelianProd fun k => (CutOutInWeight2.coord_eq_indicator (sd := sd) (r (false, k)) (r (true, k))).mono (b' := 1)
    (by split_ifs <;> norm_num)).mono (by simp)).congr fun z => (prod_boolIndicator _).symm

def selectSide (h : Bool) : BaseInputIndex J CodeBit x w ⊕ J × TaggedSlotIndex x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1) && q.2.1 == h
def exists_rounded_average (h : Bool) (m : CombinedMaskIndex x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def rowFactor (m : J → CombinedMaskIndex x → F) (z : BaseInputIndex J CodeBit x w ⊕ J × TaggedSlotIndex x w →
    F) (j : J) (θ : MaskIndex x × Fin w → F) : LaurentPoly :=
  squareInterp A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A paddedTensor c} {π : J → J} {m : J → CombinedMaskIndex x → F}
lemma cut_out_inactive_row_sum (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    CutOutInWeight2 (selectSide c h) (exists_rounded_average h (m j) w) fun y => ∑ θ, rowFactor A c m y j θ := by
  refine (((CutOutInWeight2.abelianProd fun q => CutOutInWeight2.compare_of_coordinate_dependence (T := fun y =>
      indicator2 (y (.inr (j, q)) = 0)) _ fun y y' e => by
    rw [e _ rfl]).mul (cut_out_block_equality (selectSide c h) fun q => .inl (.inr (q.1, j, q.2)))).mono
    (by simp [exists_rounded_average, z])).congr fun y => ?_
  have e : ∀ θ : MaskIndex x × Fin w → F, Sum.elim (0 : CombinedMaskIndex x → F) θ = 0 ↔ θ = 0 := by simp [funext_iff]
  simp only [rowFactor, squareInterp, a, z, ite_false, e, ← indicator_mul, mul_assoc, sum_indicator_eq_mul_right, prod_boolIndicator,
    funext_iff (g := (0 : TaggedSlotIndex x w → F)), Pi.zero_apply]

lemma cut_out_paired_row_sum (h0 : TrueBranchIndependent A) (h2 : HasPairedWeightBound A) (h : Bool) {j j' :
    J} (k : c j (.inl true) = 1 ∧ c j (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    CutOutInWeight2 (selectSide c h) (exists_rounded_average h (m j) w + exists_rounded_average h (m j') w) fun y =>
        ∑ θ, rowFactor A c m y j θ * rowFactor A c m y j' θ := by
  refine ((((h2 h (m j ∘ .inl) (m j ∘ .inr)).reindex2 (targetSide := selectSide c h) (Sum.elim (fun p => p.2.elim
    (fun i => .inl (.inl (cond p.1 j' j, .inr i))) fun q => .inr (cond p.1 j' j, q))
    fun q => .inl (.inr (q.1, j, q.2))) (by rintro (⟨_ | _, _ | _⟩ | _) <;> simp [selectSide, k])).mul
    (cut_out_block_equality (selectSide c h) fun q => .inl (.inr (q.1, j', q.2)))).mono
    (by simp only [exists_rounded_average, ← e, Function.comp_def]; linarith)).congr fun y => ?_
  simp only [rowFactor, squareInterp, k, ite_true, ite_false, ← e, Sum.elim_comp_inl_inr, Fintype.prod_bool, sum_mul, ← mul_assoc,
    mul_comm (A true _) (A false _)]
  refine sum_congr rfl fun θ _ => ?_
  rw [h0 _ _ _ fun q => y (.inl (.inr (q.1, j, q.2)))]
  congr 5 <;> ext (_ | _) <;> rfl

lemma cut_out_translated_factor_sum (h3 : HasTranslatedWeightBound paddedTensor γ) (h : Bool) (κ : squareCoords x)
    (v : hasOppositePairs fun j k => replaceActivityBit c (fun j => m j (.inr κ)) (j, k))
    (α : J × TransferRowIndex (x + 1) → F) : CutOutInWeight2 (selectSide c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + auxiliary_structure_of_components x w α else 0)
      fun y => ∑ Y, indicator2 (∀ j, Y (j, .inl (.inl true)) = α j) * (translateWitt paddedTensor c m (fun j q =>
          y (.inr (j, q))) κ Y * pairConsistencyIndicator Y) := by
  split_ifs with e
  · exact (h3 κ.2 _ v α).reindex2 (targetSide := selectSide c h) (fun p => .inr (p.1, κ.1, ⟨κ.2, p.2⟩)) fun p => by
      simp [selectSide, e, replaceActivityBit]
  · refine CutOutInWeight2.compare_of_coordinate_dependence false fun y y' o => ?_
    have : ∀ q : J × BlockCoordinate κ.2 w, y (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) = y' (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) := fun q =>
      o _ (by simp [selectSide, e])
    simp only [translateWitt, this]

lemma row_and_slot_weight_bound (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, exists_rounded_average h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have hWeightSumLeCard : ∑ κ, wt (fun j => m j (.inr (h, κ))) ≤ card J := by
    rw [← sum_wt_comm fun j κ => m j (.inr (h, κ))]
    simpa using sum_le_sum fun j (_ : j ∈ univ) => z j
  have hWeightedSumEq : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w) =
      ∑ j, ∑ κ : Fin (x + 2), if m j (.inr (h, κ)) = 1 then (κ.1 * w : ℝ) else 0 := by
    rw [sum_comm]; simp only [wt, ← sum_filter, sum_const, nsmul_eq_mul]
  rify at hWeightSumLeCard
  simp only [exists_rounded_average, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_div_assoc, ← sum_div,
      ← sum_mul, hWeightedSumEq, sum_const,
    card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hWeightSumLeCard w.cast_nonneg]

lemma cut_out_core (h0 : TrueBranchIndependent A) (h2 : HasPairedWeightBound A) (h3 :
    HasTranslatedWeightBound paddedTensor γ) (v : hasOppositePairs c) (z : ∀ j, AdmissibleMask (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (partner2 c j)) (α : squareCoords x → J × TransferRowIndex (x + 1) → F) (h : Bool) :
    CutOutInWeight2 (Sum.elim (fun _ => false) fun q : Bool × J × BlockCoordinate x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, auxiliary_structure_of_components x w (α (h,
          κ))) (Core A paddedTensor c m α) := by
  have hi := chosen_pairing_is_involution c v
  have one : ∀ j : {j // DegreeCompatible c j}, CutOutInWeight2 (selectSide c h)
      (exists_rounded_average h (m j) w + if partner2 c j = j then 0 else exists_rounded_average h (m (partner2 c j)) w)
      fun y => ∑ θ, rowFactor A c m y j θ * if partner2 c j = j then 1 else rowFactor A c m y (partner2 c j) θ := fun ⟨j, a⟩ => by
    by_cases n : partner2 c j = j
    · simpa only [n, ite_true, add_zero, mul_one] using cut_out_inactive_row_sum h (fixed_point_inactive hi n)
        ((z j).1 (fixed_point_inactive hi n))
    · simpa only [n, ite_false] using cut_out_paired_row_sum h0 h2 h (paired_activity_and_side_bits hi n a) (e j)
  refine ((CutOutInWeight2.sum2 _ ((CutOutInWeight2.abelianProd one).mul (CutOutInWeight2.abelianProd fun κ =>
    cut_out_translated_factor_sum h3 h κ (slot_mask_pairing_consistency (L :=
        Unit) hi z e κ).1 (α κ)))).mono ?_).congr fun y => sum_congr rfl fun σ _ => ?_
  · have := row_and_slot_weight_bound (w := w) h fun j => (z j).2.1 h
    rw [← sum_pair (pairing_involution_side_properties hi) fun j => exists_rounded_average h (m j) w, Fintype.sum_prod_type_right]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [← branchSelector (pairing_involution_side_properties hi) fun j θ => rowFactor A c m (Sum.elim y σ) j θ]
    rfl

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
