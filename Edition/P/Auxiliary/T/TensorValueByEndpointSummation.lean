/- Reading edition
Combines endpoint constraints, tag reconstruction and a product identity to recover the
tensor value by summing over auxiliary assignments and successive states.
-/

module

public import P.Auxiliary.C.CellLookupConsistency
public import P.Auxiliary.C.CoordinateReplacementPath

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

lemma sum_indicator_section {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → LaurentPoly) :
    ∑ b, indicator2 (b = s (r b)) * f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [bool_indicator_of_false fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, bool_indicator_of_true rfl, one_mul]

namespace Wiring
variable {𝓛 : LayeredLayout} {p : Wiring 𝓛} {w : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) → LatticeExpression (𝓛.l + 1)}

lemma endpoint_indicator_factorization (s : F) (γ : 𝓛.ControlAssignment) (sg : 𝓛.CellAssignment) :
    p.routingConstraint s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = indicator2 (sg = p.slice2 w s) *
      indicator2 (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.cellLabel w (Fin.cons s j) (g, .inr r)) := by
  rw [routingConstraint, indicator_mul]
  refine bool_indicator_congr ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : BinaryVector 𝓛.T → 𝓛.AuxIndex × BinaryVector (𝓛.l + 1) → F) (t : BinaryVector 𝓛.T × Fin 𝓛.firstRadius) :
    LatticeExpression (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma constraints_eq_tag_indicators (κ : BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) (β : BinaryVector 𝓛.T →
    𝓛.AuxIndex × BinaryVector (𝓛.l + 1) → F) :
    p.outputConstraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (indicator2 (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.cellLabel w (Fin.cons 0 j) (g, .inr r)) *
        indicator2 (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.cellLabel w (Fin.cons 1 j) (g, .inr r))) =
    indicator2 (β = p.auxAssignment w (tags β)) * indicator2 (∀ t, p.layerOf (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [outputConstraint, indicator_mul, indicator_mul, indicator_mul]
  refine bool_indicator_congr ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma prod_cells_eq_prod_join_shifted_unit (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (E : (𝓛.GateInput →
    F) → LaurentPoly) {y : BinaryVector 𝓛.T × Fin 𝓛.firstRadius → LatticeExpression (𝓛.l + 1)}
    {γ : 𝓛.ControlAssignment} (hγ : ∀ g k, γ g (.inr k) = p.auxAssignment w y g k) :
    ∏ c, 𝓛.leadingCoefficientSpace (prodGates E) (p.layerInput c (γ, (𝓛.splitCellAssignment c (p.slice2 w 0)).1,
        (𝓛.splitCellAssignment c (p.slice2 w 1)).1)) =
      ∏ j, E (p.joinShiftedUnit w y j) := by
  simp only [aux_space_eval hp hψ hγ, prodGates, Fintype.prod_prod_type]
  exact prod_comm

lemma sum_aux_states_eq_val (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (E : (𝓛.GateInput → F) →
    LaurentPoly) (κ : BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : BinaryVector 𝓛.T → 𝓛.AuxIndex × BinaryVector (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.CellAssignment,
      p.outputConstraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.routingConstraint 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.routingConstraint 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.leadingCoefficientSpace (prodGates E) (p.layerInput c (fun g => Sum.elim (κ g) (β g),
            (𝓛.splitCellAssignment c (sg c.castSucc)).1, (𝓛.splitCellAssignment c (sg c.succ)).1)) *
          indicator2 ((𝓛.splitCellAssignment c (sg c.castSucc)).2 = (𝓛.splitCellAssignment c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sum_indicator_section (p.auxAssignment w) tags (fun _ => rfl) fun y =>
    indicator2 (∀ t, p.layerOf (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.joinShiftedUnit w y j))
  have hProdEq := 𝓛.sum_replacement_paths_eq_prod (p.slice2 w 0) (p.slice2 w 1) fun c a b =>
    𝓛.leadingCoefficientSpace (prodGates E) (p.layerInput c (fun g => Sum.elim (κ g) (β g), a, b))
  have hTagEq : indicator2 (β = p.auxAssignment w (tags β)) * ∏ j, E (p.joinShiftedUnit w (tags β) j) =
      indicator2 (β = p.auxAssignment w (tags β)) *
      ∏ c, 𝓛.leadingCoefficientSpace (prodGates E) (p.layerInput c (fun g => Sum.elim (κ g) (β g),
        (𝓛.splitCellAssignment c (p.slice2 w 0)).1, (𝓛.splitCellAssignment c (p.slice2 w 1)).1)) := by
    by_cases h : β = p.auxAssignment w (tags β)
    · rw [prod_cells_eq_prod_join_shifted_unit hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [bool_indicator_of_false h, zero_mul, zero_mul]
  rw [mul_left_comm, hTagEq, ← mul_assoc, mul_comm (indicator2 _) (indicator2 _), ← constraints_eq_tag_indicators κ β, ← hProdEq, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [endpoint_indicator_factorization, Sum.elim_inr]
  ring
end Wiring

end
end AuxiliaryTheory.SignedSumProduct
