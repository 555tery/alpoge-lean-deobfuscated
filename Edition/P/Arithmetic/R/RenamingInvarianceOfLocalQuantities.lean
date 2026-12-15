/- Reading edition
Proves that simultaneous renaming preserves local heights, constrained values, local
filtration values, and the two-filtration quantity used in height transfer.
-/

import P.Arithmetic.E.EvaluationDefectAndLocalHeightBounds
import P.Auxiliary.C.ClosedSystemIsometricGroupActions
import P.Auxiliary.A.AsymptoticHeightOfClosedSubsystems

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

section Action2
variable {T : Closed2} {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) (g : Γ)

theorem height_at_action_eq2 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.heightAt (a.app g S) (a.app g n) = T.heightAt S n := by
  unfold Closed2.heightAt
  congr 1
  funext φ
  simp only [SubmoduleModel.Sub.pow_unit]
  have hp : T.scale2 (-φ) S ∈ T.C Unit := T.tensorPow_mem _ _ hS
  have hi : n ⊓ T.scale2 (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.scale2 g (-φ) S hS, ← a.inf2 g hn hp]
  unfold Closed2.stepIndex
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem finset_sup_action_and_mem2 {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.map_const_bot g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end Action2

theorem frobenius_lift_mem3 (A : ArithmeticModel) (q : Nat.Primes) (S : A.M.Sub Unit) : A.placeImage q S ∈ (A.pl q).T.C Unit :=
  (A.pure2 q S).1.1

theorem local_height_rename2 (A : ArithmeticModel) (q : Nat.Primes) (g : finiteRenamingGroup CoordSlot) (n : A.X q) (S : A.M.Sub Unit) :
    A.localHeight q (actOnSub A g S) (g • n) = A.localHeight q S n := by
  unfold ArithmeticModel.localHeight actOnSub
  rw [← A.actionCompat q g Unit S]
  exact height_at_action_eq2 (A.localAction q) g (frobenius_lift_mem3 A q S) ((A.pl q).T.closure3 Unit n.pt.2)

theorem map_vector_rename2 (A : ArithmeticModel) (q : Nat.Primes) (g : finiteRenamingGroup CoordSlot) (y z : A.M.F) :
    A.mapVector q (A.toEquivariantModel.modularAction g y) (A.toEquivariantModel.modularAction g z) = A.mapVector q y z := by
  unfold ArithmeticModel.mapVector
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toEquivariantModel.actOn_add]
  simp only [EquivariantModel.actOn_step, ← map_inf, ← A.actionCompat q g Unit]
  have h := finset_sup_action_and_mem2 (A.localAction q) g s (fun a => A.placeImage q (y.step a ⊓ z.step (c -
      a))) fun a => frobenius_lift_mem3 A q _
  rw [h.1, (A.localAction q).rel g _ (frobenius_lift_mem3 A q _) _ h.2]

theorem local_quantities_rename_invariant : HeightSizeComparisons := by
  intro A d q g n
  refine ⟨fun S => local_height_rename2 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z => map_vector_rename2 A q g y z⟩
  · unfold constrainedValue
    rw [local_height_rename2, actOnSub, d.act g S hS]
  · unfold localFiltrationValue
    rw [d.D_modularAction g hy, (A.placeData_actOn q g y y n).2]

end ArithmeticCore.E.IsAdmissibleZeta
