/- Reading edition
Defines slicing and joining maps for a lattice labeling, and shows that under injectivity
and well-formedness hypotheses the cell lookups agree, yielding a consistency indicator
and evaluation of the auxiliary space.
-/

module

public import P.Auxiliary.S.SourceAndBoundaryPairing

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

def LayeredLayout.evaluate (𝓛 : LayeredLayout) (w : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) → LatticeExpression (𝓛.l + 1))
    (y : BinaryVector 𝓛.T × Fin 𝓛.firstRadius → LatticeExpression (𝓛.l + 1)) (n : 𝓛.IsPlaneNorm) : LatticeExpression (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

lemma cond_decide_eq_one (s : F) {α : Type} (f : F → α) : cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp

namespace Wiring
variable {𝓛 : LayeredLayout} (p : Wiring 𝓛) (w : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) → LatticeExpression (𝓛.l + 1))
  (y : BinaryVector 𝓛.T × Fin 𝓛.firstRadius → LatticeExpression (𝓛.l + 1))

def cellLabel (j : BinaryVector (𝓛.l + 1)) : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.baseScale2) → F :=
  maskedPushforward (fun _ => 1) (𝓛.ψ p.change_support_weight_bound) fun o => w (o.1, .inl o.2) j
def slice2 (s : F) : 𝓛.CellAssignment := fun g k => p.cellLabel w (Fin.cons s k.2) (g, .inl k.1)
def auxAssignment (g : BinaryVector 𝓛.T) (k : 𝓛.AuxIndex × BinaryVector (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.cellLabel w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def joinShiftedUnit (j : 𝓛.GateIndex) : 𝓛.GateInput → F := Sum.elim (p.gateCoeffs j) fun s => (p.src j s.1).elim 0 (𝓛.evaluate w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.ControlAssignment}

lemma cellLabel_psi (hψ : p.IsInjectiveLayerRouting) (j : BinaryVector (𝓛.l + 1)) (o : BinaryVector 𝓛.T × 𝓛.Cell2) :
    p.cellLabel w j (𝓛.ψ p.change_support_weight_bound o) = w (o.1, .inl o.2) j := masked_pushforward_at_image hψ.inj _ o

lemma lookup_eq_cell (hψ : p.IsInjectiveLayerRouting) (hγ : ∀ g k, γ g (.inr k) = p.auxAssignment w y g k)
    (sl : (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F) {g : BinaryVector 𝓛.T} {i : 𝓛.PortIndex} {n : 𝓛.IsPlaneNorm}
    (hi : p.nodeTag c g i = some n) (li : ¬ i.isLeft) :
    𝓛.portValue (p.layerInput c (γ, (𝓛.splitCellAssignment c (p.slice2 w 0)).1, (𝓛.splitCellAssignment c
        (p.slice2 w 1)).1) g) sl i = 𝓛.evaluate w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (cell_slot_occurrence_iff hψ).1 hi
    have h := cond_decide_eq_one (j 0) fun s => p.cellLabel w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ cellLabel_psi hψ j o))
    simp only [LayeredLayout.portValue, layerInput, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (overflow_slot_occurrence_iff hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [auxAssignment, Sum.elim_inl, ← ho]
    exact cellLabel_psi hψ j o
  · obtain ⟨-, rfl⟩ := local_slot_occurrence_iff.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)

lemma consistency_indicator_eq (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (hγ : ∀ g k, γ g (.inr k) = p.auxAssignment w y g k)
    (sl : BinaryVector 𝓛.T → (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F) {x : BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F}
    (hx : x = p.layerInput c (γ, (𝓛.splitCellAssignment c (p.slice2 w 0)).1, (𝓛.splitCellAssignment c (p.slice2 w 1)).1)) :
    globalFlaggedConsistency (fun g (k : 𝓛.PortIndex × ((Bool ⊕ 𝓛.CodeBit) ⊕ BinaryVector (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.portValue (x g) (sl g) k.1)) =
    indicator2 (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.evaluate w y n) := by
  subst hx
  rw [globalFlaggedConsistency, @pairing_indicator_eq Val.empty2]
  refine bool_indicator_congr ((pairing_iff_selected_values (fun i : BinaryVector 𝓛.T × 𝓛.PortIndex =>
      p.nodeTag c i.1 i.2) (fun i => i.2.isLeft) 𝓛.centeredMatrixOfCode
    𝓛.nameCode_injective (𝓛.evaluate w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => occurrence_unique_on_side hp hψ i k) (fun i n => exists_opposite_occurrence hp hψ i)
    fun i n hi li => lookup_eq_cell hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h : p.nodeTag c i.1 i.2 = none <;> simp [layerInput, layerGateVars, h]
  · simp [layerInput, layerGateVars, hi]
  · funext k; simp [layerInput, layerGateVars, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li

lemma aux_space_eval (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (hγ : ∀ g k, γ g (.inr k) = p.auxAssignment w y g k)
    (Φ : (BinaryVector 𝓛.T → 𝓛.BlockIndex × 𝓛.GateInput → F) → LaurentPoly) :
    𝓛.leadingCoefficientSpace Φ (p.layerInput c (γ, (𝓛.splitCellAssignment c (p.slice2 w 0)).1,
        (𝓛.splitCellAssignment c (p.slice2 w 1)).1)) =
      Φ fun g k => p.joinShiftedUnit w y (g, c, k.1) k.2 := by
  let slice : BinaryVector 𝓛.T → (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.evaluate w y) k.2
  have hSliceAux : ∀ sl : BinaryVector 𝓛.T → (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F,
      ((∀ g s j, p.layerGateVars c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.evaluate w y n) ↔ sl = slice := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n <;> simp only [slice, hs]
      · exact h0 g s j (by simp [layerGateVars, occurrence_source, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [slice, hs]; rfl⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n
      · simp only [slice, hs]; rfl
      · simp [layerGateVars, occurrence_source, hs] at h
  unfold LayeredLayout.leadingCoefficientSpace
  refine (sum_congr rfl fun sl _ => ?_).trans (sum_indicator_eq_mul_right slice fun sl => Φ fun g k =>
    k.2.elim (p.gateCoeffs (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [consistency_indicator_eq hp hψ hγ sl rfl, ← mul_assoc, indicator_mul, ← bool_indicator_congr (hSliceAux sl)]
  rfl
end Wiring

end
end AuxiliaryTheory.SignedSumProduct
