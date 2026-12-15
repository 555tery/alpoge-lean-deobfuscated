/- Reading edition
Proves that finite renamings preserve filtration addition and preserve grading
cancellation whenever they fix both constituent filtrations of the grading.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (ResidueClosureModel)

theorem renaming_preserves_steps : RenamingPreservesSteps := by
  intro p _ _ W h
  refine ⟨fun x y => EquivariantModel.actOn_add _ h x y, fun n x hu hd hx => ?_⟩
  have hEquivImage := FiniteRankModel.mapFiltration_cancelsOnSteps_iff _ (W.hActDim h Unit) n.of_equiv2 hx
  change Filtration2.CancelsOnSteps (h • n.up) (h • n.down2) (h • x) at hEquivImage
  rwa [hu, hd] at hEquivImage

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
