/- Reading edition
Encodes an optional Boolean by three bits with validity constraints, defines a guarded
weighting that collapses when inactive, and shows it equals a sum over valid bit patterns
preserving reductions.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFramework

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev TriBits := Bool ⊕ Unit → F

def centeredMatrixOfCode (b : TriBits) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : TriBits) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def isValidAct (act : Prop) (b : TriBits) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma sum_two {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := Fin.sum_univ_two f
lemma sum_triBits {K : Type} [AddCommMonoid K] (f : TriBits → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun b => (b (.inl false), b (.inl true), b (.inr ())),
    fun p => Sum.elim (fun c => cond c p.2.1 p.1) fun _ => p.2.2, fun b => by ext ((_ | _) | _) <;> rfl,
    fun _ => rfl⟩ _ _ fun b => by congr 1; ext ((_ | _) | _) <;> rfl

variable (ψ : Bool ⊕ Bool → LaurentPoly) (act : Prop)
def guardedPhi (s : TriState) : LaurentPoly :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else indicator2 (s = none)
def stageCost (b : TriBits) : LaurentPoly := indicator2 (isValidAct act b) * if act then ψ (centeredMatrixOfCode b) else 1

variable {ψ act}
lemma guardedPhi_reduces {D i : ℕ} {p : GadgetParams} {I : Prop}
    (h : IsSplitGadget D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    IsSplitGadget D i p (act → I) (guardedPhi ψ act) := by
  unfold guardedPhi
  by_cases ha : act
  · simpa only [ha, ite_true, forall_true_left] using h
  · simpa only [ha, ite_false, false_imp_iff] using IsSplitGadget.trivial_extension p

lemma guardedPhi_eq_sum (s : TriState) :
    guardedPhi ψ act s = ∑ b : TriBits, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) * stageCost ψ act b := by
  rw [sum_triBits]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sum_two, guardedPhi, stageCost, isValidAct, valid, centeredMatrixOfCode, ha, funext_iff]

lemma weight_zero_of_both {b : TriBits} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : stageCost ψ act b = 0 := by
  have : ¬ isValidAct act b := fun h => by
    by_cases ha : act
    · simpa [h1] using ((h.1 ha).1 h0).1
    · simp [h.2 ha] at h0
  simp [stageCost, this]

lemma flag_of_isRight {b : TriBits} (h : (centeredMatrixOfCode b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold centeredMatrixOfCode at h; split_ifs at h <;> simp_all

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
