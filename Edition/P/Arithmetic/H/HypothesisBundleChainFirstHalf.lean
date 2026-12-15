/- Reading edition
Defines a nested chain of propositional hypothesis bundles, each extending the previous
one by one further intermediate property, from combination systems up to finite atlas
existence.
-/

import P.Arithmetic.S.SemistableReductionStatementPackage
import P.Arithmetic.G.GeneratedSubringsAndResidueReduction

namespace ArithmeticCore.Pipeline

structure HypBase : Prop

structure HypCombinationSystem : Prop extends HypBase where
  hCombination4 : Pipeline.LargeDegreeDimensionAndApproximation

structure HypLeftRegularity : Prop extends HypCombinationSystem where
  sum_ramification_le_canonical : Pipeline.FiberCardinalityBoundWithEventualEquality

structure HypValuationCompactness : Prop extends HypLeftRegularity where
  structureValue : Pipeline.ValuationExtensionAndCompactness

structure HypTensorCone : Prop extends HypValuationCompactness where
  cone_of_tensor_pair : Pipeline.RationalCoverRefinement

structure HypFreeCoordinates : Prop extends HypTensorCone where
  transfer19 : Pipeline.PlaneModelStructure

structure HypBoundedFibers : Prop extends HypFreeCoordinates where
  restrictedDiagonal : Pipeline.GeneratedRingDescentAndBaseChange

structure HypBasicGenerated : Prop extends HypBoundedFibers where
  basic : Pipeline.ResidueAndCompositeValuationProperties

structure HypClosure : Prop extends HypBasicGenerated where
  closure : Pipeline.IntegralClosureProperties

structure HypFrame : Prop extends HypClosure where
  frame : Pipeline.Frame

structure HypScaledPeriods : Prop extends HypFrame where
  lattice : Pipeline.AdaptedResidueBasisExistence

structure HypDerivationReduction : Prop extends HypScaledPeriods where
  derive : Pipeline.NormalizedDerivationReduction

structure HypValuationBounds : Prop extends HypDerivationReduction where
  valuationBounds : Pipeline.LocalRingStructure

structure HypBasisBounds : Prop extends HypValuationBounds where
  basisBounds : Pipeline.LocalRingRealization

structure HypLocality : Prop extends HypBasisBounds where
  locality : Pipeline.LocalRingIntersection

structure HypFullPairWitness : Prop extends HypLocality where
  connected : Pipeline.ReductionLocusConnected

structure HypRegularFunctions : Prop extends HypFullPairWitness where
  sections : Pipeline.DivisorSpecializationProperties

structure HypGenusBound : Prop extends HypRegularFunctions where
  bounded5 : Pipeline.SpecializationDegreeInequality

structure HypAdmissibleZeta : Prop extends HypGenusBound where
  exact : Pipeline.ReductionGenusAndBranchIdentities

structure HypLift : Prop extends HypAdmissibleZeta where
  lift : Pipeline.Lift

structure HypFinitePoints : Prop extends HypLift where
  finite : Pipeline.IsAdmissibleEmbedding

structure HypRightInvertible : Prop extends HypFinitePoints where
  surjective_to_field : Pipeline.ResidueGluingAndSimpleZeroLifting

structure HypSerreUniformity : Prop extends HypRightInvertible where
  join : Pipeline.FiniteUnionOfResidualLoci

structure HypSemistable : Prop extends HypSerreUniformity where
  semistable : Pipeline.MarkedReductionExistence

structure HypChangeOfDerivations : Prop extends HypSemistable where
  contract : Pipeline.UnstableReductionContraction

structure HypPrimitiveModel : Prop extends HypChangeOfDerivations where
  matrixPair : Pipeline.PrescribedPoleDegreeReduction

structure HypPlaneHeight : Prop extends HypPrimitiveModel where
  importedPlaneHeightTheorem : Pipeline.MonicGeneratingModelAtPlace

structure HypImportedCharts : Prop extends HypPlaneHeight where
  toImportedCharts : Pipeline.DerivationDivisorSpecializationAndCharts

structure HypSupportPoint : Prop extends HypImportedCharts where
  not_mem_of_same_center : Pipeline.NormalizedDifferentialChartExistence

structure HypGeneration : Prop extends HypSupportPoint where
  generate : Pipeline.IntegralClosureGeneratedByBoundedPoles

structure HypGroupLaws : Prop extends HypGeneration where
  uniform_integral_group_laws : Pipeline.MarkedChartFamilyExistence

structure HypConcreteEstimates : Prop extends HypGroupLaws where
  canonical : Pipeline.IntegralClosureAndSpanCriterion

structure HypLatticeEstimate : Prop extends HypConcreteEstimates where
  latticeEstimate : Pipeline.ConnectedGluedFibers

structure HypFiniteAtlas : Prop extends HypLatticeEstimate where
  finite_atlas_existence : Pipeline.AtlasExtensionWithFiniteScalars

end ArithmeticCore.Pipeline
