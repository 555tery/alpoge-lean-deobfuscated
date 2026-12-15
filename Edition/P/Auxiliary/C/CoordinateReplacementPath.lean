/- Reading edition
Characterizes the unique path replacing successive coordinate blocks of one state by
another and evaluates the constrained path sum as a product.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWirings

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

namespace LayeredLayout
variable (𝓛 : LayeredLayout)

def chain_of_normal (A B : 𝓛.CellAssignment) (t : Fin (𝓛.H + 2)) : 𝓛.CellAssignment := fun g p =>
    if p.1.1.val < t.val then B g p else A g p

lemma complement_eq_iff_agree_off_block (c : Fin (𝓛.H + 1)) (s s' : 𝓛.CellAssignment) :
    (𝓛.splitCellAssignment c s).2 = (𝓛.splitCellAssignment c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma valid_path_iff_replacement_path (A B : 𝓛.CellAssignment) (sg : Fin (𝓛.H + 2) → 𝓛.CellAssignment) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.splitCellAssignment c (sg c.castSucc)).2 = (𝓛.splitCellAssignment c (sg c.succ)).2) ↔
          sg = 𝓛.chain_of_normal A B := by
  simp only [complement_eq_iff_agree_off_block]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold chain_of_normal
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [chain_of_normal]
    · funext g p; simp [chain_of_normal, p.1.1.2]
    · have hFinValNe := Fin.val_ne_of_ne hp
      simp only [chain_of_normal, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma replacement_block_before (A B : 𝓛.CellAssignment) (c : Fin (𝓛.H + 1)) :
    (𝓛.splitCellAssignment c (𝓛.chain_of_normal A B c.castSucc)).1 = (𝓛.splitCellAssignment c A).1 := by
  funext g p; simp [splitCellAssignment, chain_of_normal]

lemma replacement_block_after (A B : 𝓛.CellAssignment) (c : Fin (𝓛.H + 1)) :
    (𝓛.splitCellAssignment c (𝓛.chain_of_normal A B c.succ)).1 = (𝓛.splitCellAssignment c B).1 := by
  funext g p; simp [splitCellAssignment, chain_of_normal]

lemma sum_replacement_paths_eq_prod (A B : 𝓛.CellAssignment) (G : Fin (𝓛.H + 1) → 𝓛.ColumnAssignment → 𝓛.ColumnAssignment → LaurentPoly) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.CellAssignment, indicator2 (sg 0 = A) * indicator2 (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.splitCellAssignment c (sg c.castSucc)).1 (𝓛.splitCellAssignment c (sg c.succ)).1 *
        indicator2 ((𝓛.splitCellAssignment c (sg c.castSucc)).2 = (𝓛.splitCellAssignment c (sg c.succ)).2) =
      ∏ c, G c (𝓛.splitCellAssignment c A).1 (𝓛.splitCellAssignment c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.CellAssignment, indicator2 (sg 0 = A) * indicator2 (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.splitCellAssignment c (sg c.castSucc)).1 (𝓛.splitCellAssignment c (sg c.succ)).1 *
        indicator2 ((𝓛.splitCellAssignment c (sg c.castSucc)).2 = (𝓛.splitCellAssignment c (sg c.succ)).2) =
      indicator2 (sg = 𝓛.chain_of_normal A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.splitCellAssignment c (sg c.castSucc)).1 (𝓛.splitCellAssignment c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prod_boolIndicator, indicator_mul, mul_comm (∏ c, _), ← mul_assoc, indicator_mul,
      bool_indicator_congr (𝓛.valid_path_iff_replacement_path A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sum_indicator_eq_mul_right]
  simp only [replacement_block_before, replacement_block_after]
end LayeredLayout

end
end AuxiliaryTheory.SignedSumProduct
