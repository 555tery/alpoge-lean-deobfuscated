/- Reading edition
Gives reduction bounds for pair consistency and a related function, combining layer
counts, index cardinalities and binary encoding lengths into explicit cost estimates.
-/

module

public import P.Auxiliary.B.BoxBudgetsAndExactReductions
public import P.Auxiliary.S.SignedReductionsAndSortingChecks
import P.Auxiliary.I.IteratedSortingForDeductionIndicator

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
attribute [local instance] Val.empty2
open ReductionCalculus

theorem pair_reduction_of_card_le_two_pow (T k : ℕ) (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit]
    [Fintype Kv] (hIndexJ : card J ≤ 2 ^ k) :
    ExactReduction (card Q * card J * (card Kv + 2 * k + 3)) 0 (card Q * card J * (card Kv + 2 * k + 2))
      (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (deductionProduct (Q := Q) (J := J) (CodeBit := Unit ⊕ CodeBit) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, h1, h2, h3, h4⟩ := exists_signed_consistency_reduction (J := J) (CodeBit := CodeBit) (Kv := Kv) hIndexJ
  have H : Reduces _ _ pairConsistencyIndicator Deduction2 := ⟨A, _, L, fun x i => x (r i), h1, h2, h3, fun _ => .coord3 _, h4⟩
  rw [mul_assoc, mul_assoc]
  exact (H.abelianProd Q).lift_translation T

private lemma layer_reduction_cost_bounds {G β L n d b τ₁ τ₂ : ℕ} (hGPos4 : 0 < G) (hBetaPos : 0 < β) (n0 : 0 < n) (hPos25 : 0 < L * d)
    (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) + L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤ 10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have L1 : 0 < L := Nat.pos_of_mul_pos_right hPos25
  have d1 : d ≤ b := (Nat.le_mul_of_pos_left d L1).trans hb
  have hBPos : 0 < b := by omega
  have v1 : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ hBetaPos
  have v0 : 0 < G * n * β := by positivity
  have e : ∀ t, G * (n * β * t) = G * n * β * t := fun t => by ring
  rw [e, e]
  generalize G * n * β = V at *
  generalize G * n = U at *
  obtain ⟨w, hw⟩ : ∃ w, w = b + τ₁ + τ₂ := ⟨_, rfl⟩
  have hOneLeVW : 1 ≤ V * w := Nat.mul_pos v0 (by omega)
  have hVBLeVW : V * b ≤ V * w := by gcongr; omega
  have hVTauTermLe : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := by gcongr; omega
  have hUTauTermLe : U * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := by gcongr; omega
  have hVTauLeVW : V * τ₁ ≤ V * w := by gcongr; omega
  have hUTauLeVW : U * τ₂ ≤ V * w := by gcongr; omega
  have hVWLeLMulVW : V * w ≤ L * (V * w) := Nat.le_mul_of_pos_left _ L1
  have hLScaledSumLe := Nat.mul_le_mul_left L (show V * (5 * (d + τ₁) + 3) + U * (5 * (d + τ₂) + 3) ≤ 16 * (V * w) by linarith)
  have hLScaledTauSumLe := Nat.mul_le_mul_left L (show 2 * (V * b) + (V * τ₁ + U * τ₂) ≤ 4 * (V * w) by linarith)
  rw [← hw]
  exact ⟨by linarith, by linarith⟩

theorem layered_reduction_bounds {T G β L B n d b τ₁ τ₂ : ℕ} (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J]
    [Fintype CodeBit] [Fintype Kv]
    (hGPos4 : 0 < G) (hBetaPos : 0 < β) (importedConstantZero : 0 < B) (hIndexJ : card J ≤ G * B * β) (hWitness :
        card CodeBit + card Kv + 1 ≤ L * d)
    (hb : L * d + card CodeBit + card Kv + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    ExactReduction (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂)) (deductionProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (both (flaggedConsistencyProduct (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (CodeBit := Fin τ₁) (Kv := Fin b))
        (flaggedConsistencyProduct (Q := Q × Fin L) (J := Fin (2 * (G * n))) (CodeBit := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_one.2 hGPos4
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_one.2 hBetaPos
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 importedConstantZero
  have H := (deduction_reduction (J := J) (CodeBit := CodeBit) (Kv := Kv) (sortingAvailable_of_le b d h1)
      (sortingAvailable_of_le ((β + 1) * b) d h2) hIndexJ (by omega)
    (by omega) hn).abelianProd Q
  have H' := H.target (g' := pair2 (productCopies Q (productCopies (Fin L) (productCopies (Fin (G +
      1)) pairConsistencyIndicator))) (productCopies Q (productCopies (Fin L) pairConsistencyIndicator)))
    (fun y k => y (k.elim (fun k => (k.1, k.2.1, .inl k.2.2)) fun k => (k.1, k.2.1, .inr k.2.2))) (fun _ => .coord3 _)
    fun y => by simp only [pair2, productCopies, prod_mul_distrib, Sum.elim_inl, Sum.elim_inr]
  have H'' := H'.target (g' := pair2 (productCopies (Q × Fin L × Fin (G + 1)) pairConsistencyIndicator)
      (productCopies (Q × Fin L) pairConsistencyIndicator))
    (fun y k => y (k.map (fun k => (k.1.1, k.1.2.1, k.1.2.2, k.2)) fun k => (k.1.1, k.1.2, k.2))) (fun _ => .coord3 _)
    fun y => by simp only [pair2, productCopies, Fintype.prod_prod_type, Sum.map_inl, Sum.map_inr]
  obtain ⟨c1, c2⟩ := layer_reduction_cost_bounds (τ₁ := τ₁) (τ₂ := τ₂) hGPos4 hBetaPos (show 0 < n by omega)
    (show 0 < L * d by omega) (show L * d ≤ b by omega)
  have C := (H''.mono (Nat.mul_le_mul_left _ c1) (Nat.mul_le_mul_left _ c2)).lift_translation T
  simp only [pair2, prod_mul_distrib] at C
  exact C.mono (le_of_eq (by ring)) le_rfl (le_of_eq (by ring))

end
end AuxiliaryTheory.SignedSumProduct
