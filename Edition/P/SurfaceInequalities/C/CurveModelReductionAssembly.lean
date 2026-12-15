/- Reading edition
Combines the nodal chart, octic function field, octic input, dualising smoothness and
reciprocal chart reductions to derive a curve model regular at one but not at zero, given
the listed prerequisites.
-/

import P.SurfaceInequalities.H.HyperellipticModelReductionStatements

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair

open SmoothCurveData

theorem exists_model_at_one_not_zero_of_reductions (h1 : ClosureDescriptionInput) (h2 : NodalChartReduction) (h3 : OcticFunctionFieldReduction) (h4 : OcticPolynomialInput) (h5 : DualisingSmoothnessReduction)
    (h6 : SectorPieceOfCramerBound) (h7 : ReciprocalChartModelReduction) (hAuxBound : ModelAtOneNotZeroReduction) : CurveArithmeticPrerequisites → WeightedCopyFamily.JacobianDerivationExists → WeightedCopyFamily.IndependentDerivationsAtDualisingZero →
    WeightedCopyFamily.BoundedLinearSystemSolution → WeightedCopyFamily.SmoothLocusOfJacobianDerivation → ExistsModelAtOneNotZero := fun b j r c s =>
  hAuxBound b (h2 j h1) (h3 b) h4 (h7 b (h5 r c s) (h6 c))

end ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair
