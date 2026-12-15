/- Reading edition
Combines a base construction with transfer hypotheses at the next level to obtain a
two-stage auxiliary representation with explicit weight bounds.
-/

module

public import P.Auxiliary.H.HeightTransferWithPairedFlags
import P.Auxiliary.C.CombinedTensorComplexityBounds
import P.Auxiliary.C.CombinedDirectionalWeightEstimate
import P.Auxiliary.A.AuxiliaryCoordinateCardinalities

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev TwoStageInput (J CodeBit : Type) (x w : ℕ) := J × ((Bool ⊕ CodeBit) ⊕ BlockCoordinate x w) ⊕ Bool × J × BlockCoordinate x w

def HasTwoStageTransfer (D i : ℕ) (p : GadgetParams) (x w s C : ℕ) : Prop := ∀ (J CodeBit : Type) [Fintype J]
    [Fintype CodeBit] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card CodeBit ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' TriBits IsPlaneNorm : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype TriBits)
      (_ : Fintype IsPlaneNorm)
    (F₁ : (TwoStageInput J CodeBit x w → F) → (A₁ → F) → LaurentPoly) (paddedTensor :
        ((TwoStageInput J CodeBit x w ⊕ A₁) ⊕ A₂ → F) → LaurentPoly)
    (r : ((TwoStageInput J CodeBit x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → TriBits → A₁) (f₂ : Bool → TriBits → A₂) (nm : ((TwoStageInput J CodeBit x w ⊕ A₁) ⊕ A₂ → F) → IsPlaneNorm → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card TriBits ≤ C * N ∧ card IsPlaneNorm ≤ C * N * (τ + 1) ∧
    hasSizeBound (C * N * (s + w)) paddedTensor ∧ (∀ z, VarsInRange i (i + 2) (paddedTensor z) ∧
        norm2 D (paddedTensor z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, DependsOnOneCoord (r · j)) ∧
    batchedBoxRep D i p N (C * N * w) (fun z : TwoStageInput J CodeBit x w → F => pairConsistencyIndicator (fun j => z (.inl j)) *
      indicator2 (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    batchedBoxRep D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (TwoStageInput J CodeBit x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => paddedTensor (Sum.elim (Sum.elim z.1 z.2) a) * pairConsistencyIndicator (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, CutOutInWeight2 (Sum.elim (fun _ => false) fun q : Bool × J × BlockCoordinate x w => q.1 == h) (b h)
        fun z : TwoStageInput J CodeBit x w → F => ∑ a₁, ∑ a₂, indicator2 (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (paddedTensor (Sum.elim (Sum.elim z a₁) a₂) * pairConsistencyIndicator (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → paddedTensor z * pairConsistencyIndicator (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open TaggedPairConsistency in
theorem two_stage_transfer_of_next_level (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : GadgetParams) (w s : ℕ),
    HasTaggedGadget D i p x w s →
    (∀ x' ≤ x + 1, HasPairedFlagTransfer D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → HasTwoStageTransfer D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s ⟨A, r1, r2, hImageEq, evalFour, hRAux, hGrowth⟩ tr J CodeBit _ _ N k τ hBound hN hT hk hw => ?_⟩
  have q := add_two_le_square (x := x)
  have c1 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  have n1 := quadratic_base_le_power (C₁ := C₁) (s := s) (x := x) (w := w) hBound
  have hBoundAux := combined_box_parameters_le (C₁ := C₁) (s := s) (x := x) (w := w) hBound
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have hCAddTauLeW : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose paddedTensor t1 t2 hEstimate13 using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J CodeBit N k τ hBound hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨codeEmbedding⟩ := Function.Embedding.nonempty_of_card_le (α := CodeBit) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := CombinedMaskIndex x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (MaskIndex x) ⊕ squareCoords x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have hQuotientBound : HasTranslatedWeightBound paddedTensor (N * w / (2 * (x + 2))) := fun κ c v α =>
      ((hEstimate13 κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [auxiliary_structure_of_components]; push_cast; ring))
  refine ⟨FirstAuxIndex J x w, SecondAuxIndex J (Fin (τ + C₁)) x w, ConsistencyRowIndex J x, TriBits J x,
      IsPlaneNorm J CodeBit x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, firstStageValue A, combinedStageValue A paddedTensor,
        taggedConsistencyRows codeEmbedding em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (selectedCoordinate q), (card_aux_indices_add_le hBound (by omega) (by omega)).trans (by gcongr),
        card_consistency_row_index_le hBound,
    (card_weight_flag_index_le hBound).trans (Nat.mul_le_mul_right _ (by omega)), (card_selected_index_le hBound hT).trans (by gcongr),
    of_size_le (auxiliary_space_combined_stage r1 t1) (n1 (by omega)), fun z => (combined_stage_range_and_norm r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two hBoundAux.1), tagged_rows_depend_on_one_coord codeEmbedding em e,
          (first_stage_batched_box_rep hImageEq evalFour hRAux).mono hBound (Nat.zero_le _),
    (second_stage_batched_box_rep paddedTensor codeEmbedding em e evalFour r2 fun κ c v =>
        (hEstimate13 κ c v).1).mono ?_ hBoundAux.2, selected_eq_implies_rows_and_flags_eq codeEmbedding em e, fun ν =>
    ⟨_, cut_out_coordinate_fiber_sum paddedTensor codeEmbedding em e hImageEq evalFour hGrowth hQuotientBound
        (fun κ c v => (hEstimate13 κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [card_direction_slot, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := sum_directional_allowances_le codeEmbedding em e evalFour (fun κ c v => (hEstimate13 κ c v).2.1) hBound h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end AuxiliaryTheory.SignedSumProduct
