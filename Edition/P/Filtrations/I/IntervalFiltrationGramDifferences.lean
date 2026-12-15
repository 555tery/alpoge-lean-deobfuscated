/- Reading edition
Computes valuations, indicator Gram pairings, and first moments for filtrations restricted
to a lattice interval by subtracting the contribution of its lower endpoint.
-/

module

public import P.Filtrations.O.OppositeFiltrationCellSplitting
public import P.Filtrations.F.FiltrationMapGramAndDistanceBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem val_inf_interval_projection (T : Icc b a) (U : L) : val (T ⊓ intervalProjection b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := ValuedLattice.val_sup_add_val_inf2 b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem gram_indicator_interval_filtration (T : Icc b a) (x : Filtration2 L) : pairing2 (indicator2 T)
    (upper_companion b a x) = pairing2 (indicator2 T.1) x - pairing2 (indicator2 b) x := by
  simp only [inner_indicator_eq_integral]
  rw [← integral_sub (integrable_centered_val_inf_step _ x) (integrable_centered_val_inf_step _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := val_inf_interval_projection T (x.step c)
  have h' := CompleteValuedLattice.val_Icc T
  dsimp only
  rw [show (upper_companion b a x).step c = intervalProjection b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem degree_restrict (x : Filtration2 L) : (upper_companion b a x).mean2 = pairing2 (indicator2 a) x - pairing2 (indicator2 b) x := by
  rw [← inner_indicator_top, gram_indicator_interval_filtration]
  rfl

variable {x x' : Filtration2 L}

end Icc

end AuxiliaryTheory.Filtration2.FiltrationGeometry
