/- Reading edition
Combines bounds for checking good assignments and their associated labels with individual
factor bounds to control the size and advice of the triple form family.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWirings
public import P.Auxiliary.L.LocalCircuitsWithAdvice
import P.Auxiliary.L.LayoutOutputConsistencyConstraints
import P.Auxiliary.T.TripleFormRepresentationBounds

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

theorem good_assignment_family_size {𝓛 : LayeredLayout} {x c : ℕ} (hψ : 𝓛.IsGoodHash) (hn : 𝓛.HasRoutingCircuit c)
    (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (c + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x)
    (hMulLe33 : x ≤ 2 ^ 𝓛.T) : @hasFamilySizeWithAdvice Val.empty2 _ _ _ (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : WiringFamily 𝓛 x)
      (y : BinaryVector 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.GateVarIndex ⊕ 𝓛.Cell2 × Fin 𝓛.b ⊕ Fin 𝓛.firstRadius → F) =>
      indicator2 (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.exists_routing fun g k => y g (.inl k)).layerGateVars c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.exists_routing fun g k => y g (.inl k)).change_support_weight_bound (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          indicator2 ((P.exists_routing fun g k => y g (.inl k)).layerOf (g, .inr (.inl (r, false))) ≠ none)) :=
  parameterized_layout_output_test hψ hn hb h5 h6 h7 hMulLe33

theorem triple_form_family_size [V : Val] {𝓛 : LayeredLayout} {x c s α : ℕ} (hψ : 𝓛.IsGoodHash) (hn :
    𝓛.HasRoutingCircuit c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (c + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x) (hMulLe33 : x ≤ 2 ^ 𝓛.T)
    (BoundedWittIndex : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.LayerInputIndex ⊕ Bool × 𝓛.RestIndex → F) →
        LaurentPoly) (hB : ∀ c, hasSizeWithAdvice s α (BoundedWittIndex c)) :
    hasFamilySizeWithAdvice (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.Cell2 + (𝓛.l + 2) * card 𝓛.AuxIndex))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : WiringFamily 𝓛 x) (y : BinaryVector 𝓛.T → 𝓛.Place2 → F) =>
      P.tripleForm (fun a => 𝓛.wireValue y (a.1, .inr a.2)) (fun c z a b => BoundedWittIndex c (join2 z a b))
          (𝓛.cellsFromWires 0 y) (𝓛.cellsFromWires 1 y) := by
  have layerGateVars : PackedStages.RoutingDataFamilyBound 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    @hasFamilySizeWithAdvice.mono Val.empty2 _ _ _ _ _ _ _ _ _ (good_assignment_family_size hψ hn hb h5 h6 h7
        hMulLe33) le_rfl le_rfl fun P y =>
      bool_indicator_congr (and_congr_right' (PackedStages.routing_data_eq_iff (y := fun g k => y g (.inr k))).symm)
  exact (PackedStages.triple_form_family_bound layerGateVars hn hb hB).mono (PackedStages.quadratic_base_le_power h5 h6 h7)
      (PackedStages.parameter_overhead_le h5 h7) fun _ _ => rfl

end
end AuxiliaryTheory.SignedSumProduct
