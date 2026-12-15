/- Reading edition
Defines implications combining smooth models, period representations, section estimates,
matrix descent, and local disc bounds to derive valuative conditions for constant curves.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

def ModelRealizationAfterModificationStep : Prop := CommonDegreeIdealGenerators → ModelRealizationAfterModification

def SmoothModelExistenceStep : Prop := ModelSchemeExistence → ModelRealizationAfterModification → SmoothModelExists

def DominatingMinorSystemExistenceStep : Prop := ExistsDominatingTranscendenceBasisRatios → DominatingMinorSystemExistence

def TerminalConsequenceStep : Prop := DominationIffBoundedMonicRelation → SectionExistenceAndDimensionBound

def PeriodPolynomialComparisonStep : Prop := RootMonodromy → EvaluationBoundOfDomination

def PenultimateConsequenceStep : Prop := PrincipalOpenApproximation → DominationOfLinearCombinationBound

def TerminalInput : Prop := GramExistenceAndDeterminantChange → RootMonodromy → ExistsPeriodRepresentationWithDenominator → BranchDerivativeCompatibility → EvaluationBoundOfDomination →
    PeriodFrameAvoidingZeroLocus

def LeftTerminalInput : Prop := EvaluationBoundOfDomination → LowerLengthBoundOfPolynomialGrowth → GenericLowerLengthBoundOfSection

def TowerHeightBound : Prop := DominationOfLinearCombinationBound → QuantitativeMatrixDescent

def ValuativeFormsOfLocalDiscBoundsStep : Prop := DominatingMinorSystemExistence → ValuativeFormsOfLowDegreeSection → SectionExistenceAndDimensionBound → PeriodFrameAvoidingZeroLocus →
    GenericLowerLengthBoundOfSection → QuantitativeMatrixDescent → PeriodWeightExistence → independentPolynomialFamily → ValuativeFormsOfLocalDiscBounds

def ValuativeFormsOfConstantCurvesStep : Prop := ModelExists → SmoothModelExists → ConeOfSmoothModel → Birational2 → LocalBoundOfConstantEntireCurves →
    ValuativeFormsOfLocalDiscBounds → ValuativeFormsOfConstantCurves

def LeftConclusionOfModelAndBirational : Prop := ModelExists → SmoothModelExists → ConeOfSmoothModel → Birational2 → LocalBoundOfDiscChainSeparation →
    ValuativeFormsOfLocalDiscBounds → ValuativeFormsOfChainSeparation

def ConstantCurveValuativeConclusionStep : Prop := ImportedBombieriLang → InfiniteProjectiveSubsetExtraction → ValuativeFormsOfConstantCurves → HyperbolicFinite2

end ArithmeticCore.Hyperbolic2
