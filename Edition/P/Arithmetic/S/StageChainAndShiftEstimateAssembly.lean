/- Reading edition
Combines chain filtrations, weight and degree estimates, rescaling monotonicity,
coefficient bounds and shift estimates to establish the stage chain filtration principle.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

namespace ArithmeticCore.FixedDegree2

theorem assemble_chain_and_shift_estimates (chain : StageCriterionFromGenerators) (mono : WeightBoundRelaxation) (ev_constant_lift : IdentitySegmentEqualsShift)
    (change : SegmentBlockMatrixTransfer) (weight : WeightBoundOfSlotDegreeSum) (degree : UnitWeightSlotDegreeFormula) (hDegreeStep4 : RescalingFormulaBoundMono)
    (segment_coefficient_filtration_bound : SegmentCoefficientFiltrationBound) (reindexMono : FilteredSpanReindexMono) (top : TerminalStageBoundReduction) (auxiliary : LocalStageCoefficientBound)
    (sectionMassDefect : ChartTailBoundReduction) (auxiliary_structure_of_components : StageBetaBoundReduction) (inverse : StageInverseReduction) (sectionFamily_exists : StageTailBoundReduction)
    (shift : ActiveKeyBoundReduction) (step : RowInterpolationReduction) (false_of_approximation_and_cells : GlobalStageEstimate) (diagonalIteratedJump : StageSequenceBound) :
    StageChainFiltrationAssembly := by
  intro span linear nondeg normal compactAux growthAux G hG
  have inv := inverse span
  exact diagonalIteratedJump chain span weight segment_coefficient_filtration_bound reindexMono degree
    (step span nondeg weight (top span normal mono weight reindexMono)
      (auxiliary_structure_of_components span linear nondeg growthAux weight (auxiliary span compactAux hDegreeStep4 weight)
        (sectionMassDefect span linear change))
      (sectionFamily_exists span linear change inv))
    (shift span linear ev_constant_lift weight inv) G (false_of_approximation_and_cells span degree G hG)

end ArithmeticCore.FixedDegree2
