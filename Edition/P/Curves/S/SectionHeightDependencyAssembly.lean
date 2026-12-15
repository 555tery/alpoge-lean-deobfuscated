/- Reading edition
Combines Jacobian consequences, analytic branch data, differential identities and base
change results to obtain parameter invariance and equivalences for section heights.
-/

import P.Curves.P.PluriformMassAndLaurentExpansions

namespace ArithmeticCore.SmoothCurveData

structure ArithmeticPrerequisites : Prop extends CurveArithmeticPrerequisites, AuxiliaryNonvanishingResults where
  wordSpec : PoleOrderDegreeAndClosure
  vanishing_of_vanishing_on_generators : LocalCharacterization

theorem MainHypotheses2.second_effective_companion (s : MainHypotheses2) (b : CurveArithmeticPrerequisites) :
    ArithmeticPrerequisites := ⟨b, s.top b, s.inputAlpha b, s.inputUpsilon b⟩

def ComplexBranchesOfJacobian : Prop := ArithmeticPrerequisites → GoodReductionData
def CommonPointwiseOfComplexBranches : Prop := ArithmeticPrerequisites → GoodReductionData → ComplexParametrization
def IntegralChangeOfPointwiseData : Prop := ArithmeticPrerequisites → ComplexParametrization → MassChangeOfParameter
def ParameterDataOfJacobian : Prop := ArithmeticPrerequisites → CurveMassEqEmbeddingMass
def DifferentialPowersOfJacobian : Prop := ArithmeticPrerequisites → PluriformBasis
def MainImplication : Prop := ArithmeticPrerequisites → LocalCriterion
def IntegralComparisonOfDerivativeBounds : Prop := ArithmeticPrerequisites → MassChangeOfParameter →
    LocalCriterion → UnitMassIffEmbeddingMassLeOne
def DifferentialBoundsOfImportedChain : Prop := ArithmeticPrerequisites → PluriformBasis → LocalCriterion → IntegralFormIffLogarithmic
def LocalDifferentialGenerators : Prop := ArithmeticPrerequisites → PluriformBasis → LocalPluriformParameterExistence
def RegularityOfLocalGenerators : Prop := ArithmeticPrerequisites → PluriformBasis → LocalCriterion →
    LocalPluriformParameterExistence → PluriformRegularityCriterion
def PolarExpansionOfRegularity : Prop := ArithmeticPrerequisites → PluriformBasis → LocalCriterion →
    LocalPluriformParameterExistence → PluriformRegularityCriterion → PolarFormIffRegularAway
def MassDataOfJacobian : Prop := ArithmeticPrerequisites → ExpansionParameterAndValueCriteria
def BaseChangeInputOfJacobian : Prop := ArithmeticPrerequisites → IntegralClosureBaseChange
def BaseChangeConsequenceOfInput : Prop := ArithmeticPrerequisites → IntegralClosureBaseChange → LaurentExpansionBaseChange
def CurveTransportOfJacobian : Prop := ArithmeticPrerequisites → CurveFunctionFieldBaseChange
def RationalCentresOfJacobian : Prop := ArithmeticPrerequisites → RationalPointEnumerationCriterion
def ParameterAndMassOfIntegralChange : Prop := ArithmeticPrerequisites → MassChangeOfParameter →
    CurveMassEqEmbeddingMass → PluriformBasis → ExpansionParameterAndValueCriteria → ParameterAndMassInvariance
def CurveBaseChangeOfRationalCentres : Prop := ArithmeticPrerequisites → LaurentExpansionBaseChange →
    CurveFunctionFieldBaseChange → RationalPointEnumerationCriterion → CurveBaseChangeProperties2
def SectionHeightOfPolarExpansion : Prop := ArithmeticPrerequisites → CurveMassEqEmbeddingMass → LocalCriterion →
    UnitMassIffEmbeddingMassLeOne → IntegralFormIffLogarithmic → PolarFormIffRegularAway →
  ExpansionParameterAndValueCriteria → SectionHeightIffPolarForms
def HeightEquivalencesOfBaseChange : Prop := ArithmeticPrerequisites → RationalPointEnumerationCriterion →
    CurveBaseChangeProperties2 → SectionHeightIffPolarForms → SectionHeightEquivalences

structure SectionHeightReductions : Prop where
  alpha3 : ComplexBranchesOfJacobian
  beta3 : CommonPointwiseOfComplexBranches
  gamma9 : IntegralChangeOfPointwiseData
  delta9 : ParameterDataOfJacobian
  epsilon5 : DifferentialPowersOfJacobian
  zeta5 : MainImplication
  eta3 : IntegralComparisonOfDerivativeBounds
  theta5 : DifferentialBoundsOfImportedChain
  iota : LocalDifferentialGenerators
  kappa44 : RegularityOfLocalGenerators
  lambdaData : PolarExpansionOfRegularity
  mu4 : MassDataOfJacobian
  nu5 : BaseChangeInputOfJacobian
  xi2 : BaseChangeConsequenceOfInput
  omicron : CurveTransportOfJacobian
  piData : RationalCentresOfJacobian
  rho9 : ParameterAndMassOfIntegralChange
  sigma3 : CurveBaseChangeOfRationalCentres
  tau6 : SectionHeightOfPolarExpansion
  upsilon : HeightEquivalencesOfBaseChange

structure SectionHeightResults : Prop where
  parameter_and_mass_invariance : ParameterAndMassInvariance
  curve_base_change_properties : CurveBaseChangeProperties2
  section_height_iff_polar_forms : SectionHeightIffPolarForms
  comparison6 : SectionHeightEquivalences
  injectivity : RationalPointEnumerationCriterion

theorem SectionHeightReductions.top (s : SectionHeightReductions) (b : ArithmeticPrerequisites) : SectionHeightResults :=
  have branch' := s.alpha3 b
  have hBranch2 := s.beta3 b branch'
  have hBranchData := s.gamma9 b hBranch2
  have hBase28 := s.delta9 b
  have hStage6 := s.epsilon5 b
  have hChain4 := s.zeta5 b
  have hBranchChain := s.eta3 b hBranchData hChain4
  have hStageChain := s.theta5 b hStage6 hChain4
  have hStageStep2 := s.iota b hStage6
  have hChainStep := s.kappa44 b hStage6 hChain4 hStageStep2
  have hChainResult := s.lambdaData b hStage6 hChain4 hStageStep2 hChainStep
  have hBaseAux5 := s.mu4 b
  have hInput14 := s.nu5 b
  have hInputStep2 := s.xi2 b hInput14
  have hLeft8 := s.omicron b
  have hRight8 := s.piData b
  have hBranchResult := s.rho9 b hBranchData hBase28 hStage6 hBaseAux5
  have hCombined10 := s.sigma3 b hInputStep2 hLeft8 hRight8
  have hChainConclusion := s.tau6 b hBase28 hChain4 hBranchChain hStageChain hChainResult
    hBaseAux5
  have hConclusion7 := s.upsilon b hRight8 hCombined10 hChainConclusion
  ⟨hBranchResult, hCombined10, hChainConclusion, hConclusion7, hRight8⟩

end ArithmeticCore.SmoothCurveData
