/- Reading edition
Defines the implication combining curve specialization, differential bases, elimination,
height estimates and point counting inputs to obtain quantitative integral and Thue
bounds.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Consequences.D.DualDerivativeAndFormHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds

def QuantitativeIntegralAndThueAssembly : Prop :=
  GrowthClosureProperties → PolynomialBoundProperties → PlaceResidueProperties → SumIntDetClosure → VanishingHankelPadeExistence →
  HasGaussianFiltrationModel modelDegreeBound → NumberFieldHeightFacts → CurveModelSpecializationDichotomy →
      GenusPreservedBySpecialization → BirationalModelSpecialization → TraceDualCriterion →
      TwoChartIntegralBasisExistence →
  DifferentialBasisProperties → RegularDualBasisExistence → IndependentCurveCopiesExistence → CurveCopiesEmbedding →
      CurveBaseChangeWithDerivations → KernelLocalDataExistence → KernelMatrixRepresentation →
  CompatibleKernelExpansionExistence → KernelDeterminantCongruence → TaylorHomAndHankelProperties →
      IndependentEvaluationDetNonzero → EvaluationRatioDerivativeProperties →
      TensorValuationExtension.AlgebraicLogDerivativeControl →
  PolynomialExtensionOfClosure → HankelBoundOfClosure → TruncatedKernelElimination → WeightedResultantElimination →
      ValuationLiftFromPlaces → BoundedDifferentialModelAssembly →
  PoleHeightBoundAssembly → SmoothBasisBounds → LocalUnitBoundAssembly → DiscriminantNorthcottStatement →
      PointCountFromTraceDual → NumberFieldDescentAssembly →
  AlgebraicPowerSeriesAssembly → EvaluationVanishingAssembly → DualDerivativeHeightReduction →
      SpecializedFormHeightReduction → PadeEliminationAssembly → AverageHeightBoundAssembly →
  IndependentEvaluationAssembly → BoundedModelConsequenceAssembly → LargeHeightPlaceCountAssembly →
      SmallHeightPlaceAssembly → ModelHeightBounds → ExplicitCurvePointBoundReduction →
  UniformCountAssembly → QuantitativeIntegralAndThueBounds

end ArithmeticResults.Curves2
