/- Reading edition
Proves invariance of local height under simultaneous renaming and derives invariance of
constrained values on generated submodules and local values on finite basic filtrations.
-/

import P.NumberFields.L.LocalFiltrationAndBusemannEstimatesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

private theorem height_at_action_eq {T : Closed2} {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.heightAt (a.app g S) (a.app g n) = T.heightAt S n := by
  unfold Closed2.heightAt
  congr 1
  funext φ
  have hX : n ⊓ T.scale2 (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.tensorPow_mem _ _ hS)
  simp only [SubmoduleModel.Sub.pow_unit]
  rw [← a.scale2 g _ S hS, ← a.inf2 g hn (T.tensorPow_mem _ _ hS)]
  unfold Closed2.stepIndex
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]

private theorem local_height_renaming_eq (A : LocalExpansionData) (q : Nat.Primes) (g : finiteRenamingGroup)
    (T : A.M.Sub Unit) (n : A.X q) :
    A.B.localHeight q (A.actOnSub g T) (g • n) = A.B.localHeight q T n := by
  unfold ArithmeticModel2.localHeight
  rw [← A.B.actionCompat q g Unit T]
  exact height_at_action_eq (A.B.localAction q) g (A.B.pure2 q T).1.1 ((A.bracket2 q).T.closure3 _ n.pt.2)

theorem local_value_invariance : LocalValueInvariance := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [LocalExpansionData.constrainedValue, LocalExpansionData.constrainedValue, A.deg_action_of_generated g hT,
      local_height_renaming_eq]
  · rw [LocalExpansionData.localFiltrationValue, LocalExpansionData.localFiltrationValue]
    change A.D (A.toEquivariantModel.modularAction g y) - Real.log q * (A.bracket2 q).b
        (A.toEquivariantModel.modularAction g y) (g • n) = _
    rw [A.D_modularAction g hy, (A.placeData_actOn q g y y n).2]

end ArithmeticCore.NumberFields.BoxEstimates
