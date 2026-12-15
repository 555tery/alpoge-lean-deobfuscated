/- Reading edition
Combines hypotheses on orbit data, tagged coordinates, frame transformations, cancellation
and torus compatibility to establish the conditional existence of frame gradings.
-/

import P.NumberFields.O.OrbitFrameTransformationLawsPart2
import P.NumberFields.T.TransportedColumnGradingConditionsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
    AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

theorem frame_gradings_of_orbit_line_laws (data : OrbitLineRealizationExistence) (hColumnData :
    TaggedCoordinateRenaming) (move : RealizedLineRenamingReduction) (base : OrbitFrameBaseLaw)
    (congr : FrameCombinationCongruence) (hEquivariant : FrameCombinationRenaming) (names : TaggedBasisTransport)
        (pull : OrbitFramePullbackLaw) (eval_pairing_cancels : TransportedGradingCancellation)
    (hTransported : TransportedColumnApproximation) (remove_basic_tensor : CommonCompatibleColumnExtension)
        (shearMatrix : DigitShearCompatibility) (second : UpdatedCoordinateGradingExistence) (hFiltrationRenaming :
        CoordinateFiltrationRenaming)
    (grading_rep : ColumnTorusRenaming) : FrameGradingsOfOrbitLines := by
  intro _ moveInput lines p _ _ W _ D S U lam m hU hI ok
  have hMoved : RealizedLineRenamingCompatibility := move moveInput
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨orbitFrameCombination R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base hColumnData p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a hDataZ hPullInput hw
    exact pull hColumnData hMoved names p W D S U lam m hU hI ok R Z L w a hDataZ hPullInput hw
  · intro A σ _ _ _ Z w a g hDataZ hw
    exact hEquivariant hColumnData hMoved p W D S U lam m hU hI ok R Z w a g hDataZ hw
  · intro A σ _ _ _ Z w w' a hDataZ hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a hDataZ hw hc
  · intro A _ _ Z l hDataZ
    have e0 : (1 : LinearGroup p m).1 (basisVector 0) = basisVector 0 := rfl
    have e1 : modularAction (1 : LinearGroup p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, rename2 (chooseBasisRenaming m Z) (coordForm (Function.Embedding.refl ℕ) ((1 :
        LinearGroup p m).1 (basisVector (positiveIndex A k)))) = Z k :=
      hColumnData p m Z hDataZ
    exact ⟨_, eval_pairing_cancels p W D S U lam m hU hI ok R Z _ 1 l hDataZ e0 e1 spec,
      hTransported hColumnData hMoved p W D S U lam m hU hI ok R Z _ 1 l hDataZ e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' hDataZ hZ'
    exact remove_basic_tensor hColumnData hMoved eval_pairing_cancels hTransported hFiltrationRenaming grading_rep
        p W D S U lam m hU hI ok R Z Z' hDataZ hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact shearMatrix p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second hColumnData hMoved eval_pairing_cancels hTransported hFiltrationRenaming grading_rep p W D S
        U lam m hU hI ok R ι i l c hc

end ArithmeticCore.NumberFields.AuxiliaryEstimates
