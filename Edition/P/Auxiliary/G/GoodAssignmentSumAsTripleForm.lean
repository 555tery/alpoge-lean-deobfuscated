/- Reading edition
Expresses the sum of tensor values over good assignments as a triple form using equality
checks and the two endpoint restrictions of the input.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWirings
import P.Auxiliary.T.TensorValueByEndpointSummation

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

theorem sum_good_val_eq_triple_form {𝓛 : LayeredLayout} {x : ℕ} (P : WiringFamily 𝓛 x) (hψ : 𝓛.IsGoodHash) (hb :
    𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.GateInput → F) → LaurentPoly)
    (w : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) → LatticeExpression (𝓛.l + 1)) :
    ∑ κ, indicator2 (P.good κ) * (P.exists_routing κ).val E w =
      P.tripleForm (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.leadingCoefficientSpace (prodGates E) z * indicator2 (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [WiringFamily.tripleForm, joinedRays, @sum_assignments_sum_type Val.empty2]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← Wiring.sum_aux_states_eq_val (P.ok κ h) (Wiring.valid_routing_of_withinBounds (P.ok κ h) hψ hb) E κ,
      bool_indicator_of_true h, one_mul]
    simp only [Sum.elim_inl, bool_indicator_of_true h, one_mul]
  · simp only [Sum.elim_inl, bool_indicator_of_false h, zero_mul, sum_const_zero]

end
end AuxiliaryTheory.SignedSumProduct
