/- Reading edition
Shows that group actions commute with shifted unit joins and uses this to prove invariance
of local and weighted shifted relations under renaming.
-/

import P.Arithmetic.S.SegmentBoundsAndBusemannDiscrepancy
import P.Auxiliary.C.ClosedSystemIsometricGroupActions
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

theorem join_shifted_unit_action2 {T : Closed2} {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.joinShiftedUnit φ (a.app g S) = a.app g (T.joinShiftedUnit φ S) := by
  unfold Closed2.joinShiftedUnit
  rw [a.sup g _ hS _ (T.tensorPow_mem _ _ Closed2.base_pow_mem_closed), a.app_tensorPow_base]

theorem local_shifted_rel_rename (A : ArithmeticModel) (ℓ : Nat.Primes) (g : finiteRenamingGroup CoordSlot) (φ :
    ℝ) (U U' : A.M.Sub Unit) :
    LocalRelations.localShiftedRel ℓ φ (actOnSub A g U) (actOnSub A g U') = LocalRelations.localShiftedRel ℓ φ U U' := by
  have hU : A.placeImage ℓ U ∈ (A.pl ℓ).T.C Unit := (A.pure2 ℓ U).1.1
  have hU' : A.placeImage ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.pure2 ℓ U').1.1
  have hW : (A.pl ℓ).T.joinShiftedUnit φ (A.placeImage ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold Closed2.joinShiftedUnit
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.tensorPow_mem _ _ Closed2.base_pow_mem_closed)
  unfold LocalRelations.localShiftedRel actOnSub
  rw [← A.actionCompat ℓ g Unit U, ← A.actionCompat ℓ g Unit U', join_shifted_unit_action2 (A.localAction ℓ) g φ hU',
    (A.localAction ℓ).rel g _ hU _ hW]

theorem weighted_shifted_relation_rename : hTLarge2 := by
  intro A g m φ U U'
  unfold Preliminaries.weightedShiftedRelation
  exact Finset.sum_congr rfl fun ℓ _ => by rw [local_shifted_rel_rename]

end ArithmeticCore.E.IsAdmissibleZeta
