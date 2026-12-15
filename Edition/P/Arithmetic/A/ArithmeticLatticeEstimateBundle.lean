/- Reading edition
Defines the conjunction of all arithmetic lattice estimate statements, including relation
bounds, degree and height bounds, exceptional prime counts, base change, recovery, and
Gaussian step estimates.
-/

import P.Arithmetic.G.GaussianStepEstimateStatements

section

noncomputable section

namespace ArithmeticCore.E.Preliminaries

def basicArithmeticLatticeEstimates : Prop :=
  WeightedShiftedRelationBounds ∧ WeightedShiftedRelationTriangle ∧ degreeAndJoinDefectBounds ∧
      GeneratedEvalDegreeBound ∧ extendLie ∧ PrimeSubsetSelection ∧ ExpressionDefectExceptionalPrimesBound ∧
      ReductionSupInfDistBound ∧ ReductionEvalDistBound ∧ UnipotentCriterion ∧ totalVGram ∧ HasBoundedEqualityExpansion ∧
      reducedFiltrationStepEstimate

end ArithmeticCore.E.Preliminaries
