/- Reading edition
Computes cardinalities of basic index types and derives polynomial bounds for auxiliary
coordinates, selected coordinates and combined representation parameters.
-/

module

public import P.Auxiliary.T.TwoStageBoxRepresentation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J CodeBit : Type} [Fintype J] [Fintype CodeBit]

lemma card_direction_slot : card (squareCoords x) = 2 * (x + 2) := by simp
lemma card_mask_index : card (CombinedMaskIndex x) = 3 * x + 7 := by simp; omega
lemma card_row_aux_index_le (h : 3 * x + 7 ≤ w) : card (MaskAssignmentIndex x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma card_tagged_slot_index_le : card (TaggedSlotIndex x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma card_weight_flag_index_le (hN : card J ≤ N) : card (TriBits J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma card_translated_row_index_le (hN : card J ≤ N) : card (squareCoords x × J × TransferRowIndex (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (TransferRowIndex (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, card_direction_slot]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma card_consistency_row_index_le (hN : card J ≤ N) : card (ConsistencyRowIndex J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := card_translated_row_index_le (x := x) hN
  have : card (Option (MaskIndex x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma add_two_le_square : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma card_aux_indices_add_le (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (FirstAuxIndex J x w) + card (SecondAuxIndex J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((card_row_aux_index_le h).trans (Nat.mul_le_mul_right w
      (Nat.mul_le_mul_left 2 add_two_le_square)))
    (card_tagged_slot_index_le (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((card_weight_flag_index_le (x := x) hN).trans (Nat.mul_le_mul_right N
      (Nat.mul_le_mul_left 5 add_two_le_square)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (card_translated_row_index_le (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := squareCoords x × _), Fintype.card_prod J, Fintype.card_sum (α := MaskAssignmentIndex x w),
    Fintype.card_prod Bool (TriBits J x), Fintype.card_prod (squareCoords x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma card_selected_index_le (hN : card J ≤ N) (hT : card CodeBit ≤ τ) : card (IsPlaneNorm J CodeBit x) ≤ 100 *
    (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ CodeBit) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (add_two_le_square (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (CombinedMaskIndex x) ≤ 4 * (x + 2) ^ 2 by
    have := add_two_le_square (x := x); rw [card_mask_index]; omega)) t
  have a3 := Nat.mul_le_mul (card_translated_row_index_le (x := x) hN) t
  have hMulLe := Nat.mul_le_mul ((card_weight_flag_index_le (x := x) hN).trans (Nat.mul_le_mul_right N
      (Nat.mul_le_mul_left 5 add_two_le_square))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := squareCoords x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (CombinedMaskIndex x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma quadratic_base_le_power (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × TriBits J x) + (card (Bool × TriBits J x) +
    (card J * (200 * (s + x * w + card (MaskAssignmentIndex x w) + card (TaggedSlotIndex x w))) +
        card (squareCoords x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := add_two_le_square (x := x)
  have a1 : s + x * w + card (MaskAssignmentIndex x w) + card (TaggedSlotIndex x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := card_row_aux_index_le h; have := card_tagged_slot_index_le (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((card_weight_flag_index_le (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, card_direction_slot]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma combined_box_parameters_le (hN : card J ≤ N) : card J * (2 * s) + card (squareCoords x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (squareCoords x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := add_two_le_square (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [card_direction_slot]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
