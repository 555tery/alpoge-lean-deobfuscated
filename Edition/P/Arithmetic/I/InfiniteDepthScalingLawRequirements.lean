/- Reading edition
Defines a proposition collecting the coordinate, limit, degree compatibility, window
weight, and lifted constraint laws needed for infinite depth scaling.
-/

import P.Arithmetic.I.InfiniteDepthScalingWeights
import P.Arithmetic.I.IntegerCoordinateShears
import P.Arithmetic.L.LiftedConstraintLatticeModelsPart2
import P.Arithmetic.W.WittCoordinateLaws
import P.Arithmetic.L.LimitEstimatesAndPrimeSelection
import P.Arithmetic.W.WittDegreeTransferLaws
import P.Arithmetic.W.WindowWeightComparisonEstimates
import P.Arithmetic.A.ArithmeticLatticeEstimateBundle
import P.Arithmetic.I.IndependentLevelLiftingLaws
import P.Arithmetic.S.SegmentBoundsAndReduction
import P.Arithmetic.L.LiftedRuleEstimateSpecifications

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

structure InfiniteDepthScalingLaws : Prop where
  var : wittCoordinateLaws
  isWellFormed : limitEstimateLaws
  rep : DegreeCompatible.DegreeTransferLaws
  degree_compatibility_conclusions : DegreeCompatible.DegreeTransferConsequences
  fib : WindowWeightTheory.CoreTransvectionFiberLaws
  window_weight_conclusion : WindowWeightTheory.TransvectionTransferStatement
  steps : Preliminaries.basicArithmeticLatticeEstimates
  patchState : HasBoundedFibers.IndependentRenamingLaws
  exact : IsAdmissibleZeta.AdmissibleZetaLaws
  cmFieldPropertiesProof : LiftedConstraints.ruleExpressionListBounds

end ArithmeticCore.E.InfiniteDepthScaling
