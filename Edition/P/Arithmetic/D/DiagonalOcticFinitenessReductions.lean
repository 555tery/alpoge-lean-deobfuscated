/- Reading edition
Defines finiteness for primitive nondegenerate diagonal octic solutions and assembles
conditional reductions from valuation complexes and approximation estimates to a
representation by paired quadratics.
-/

import P.Arithmetic.L.LocalRealizabilityConditions

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

def PrimitiveDiagonalOcticFiniteness : Prop := ∀ c : Fin 4 → ℤ, (∀ i, c i ≠ 0) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite

def ForAllDyadicData (P : ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → K → Prop) :
    Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (la : K), ‖(2 : K)‖ = 1 / 2 → P K F D a la

def PairingCriterionOfMatchedBasic : Prop := ForAllDyadicData fun K F _ _ _ D a _ =>
    RegularDerivationWithConstantKernel D → IsCurveFunctionField K F → ComplexExists D →
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a → OctavicParametrization (pairing_radical_bound a)
def TwoAdicDerivationAndComplexExistence : Prop := PadicModelTransfer fun p _ F _ _ D => p = 2 →
    RegularDerivationWithConstantKernel D ∧ IsCurveFunctionField (PadicAlgCl p) F ∧ ComplexExists D
def FiniteNormalizedRationalQuadruples : Prop := ∀ (R : Type) [Field R] [CharZero R],
  {u : Fin 4 → ℚ | u 0 = 1 ∧ (∀ i, u i ≠ 0) ∧ OctavicParametrization fun i => (u i : R)}.Finite

def TranscendentalCoordinateSpec : Prop := ForAllDyadicData fun K F _ _ _ _ a _ => IsCurveFunctionField K F →
    Transcendental K (a 1) → Spec K (a 1)
def ComplexExistenceFromVanishingAtlas : Prop := Over fun p _ F _ _ D => p = 2 → ∀ l (A : SquareStepRayCover l D),
    A.HasAdmissibleFactorizations → RegularDerivationWithConstantKernel D →
  IsCurveFunctionField (PadicAlgCl p) F → ComplexExists D
def LocalApproximationFromComplex : Prop := ForAllDyadicData fun _ _ _ _ _ D a la => ComplexExists D →
    BaseHypotheses D a la → ResidueApproxStatement D a la
def NormalizedWeightedColumnReduction : Prop := ForAllDyadicData fun K F _ _ _ D a ζ => ζ ^ 8 = -1 →
    RegularDerivationWithConstantKernel D → IsCurveFunctionField K F → ComplexExists D →
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a →
  ∃ i la, let b := ExistsOcticWithUniqueSingularRoot.reorderCoordinates (algebraMap K F ζ) i a; let b' := fun j => b j / b 3
    BaseHypotheses D b' la ∧ (ExistsBalancedUnit K b' ∨ SignedSumProduct K b' ∧ ExistsResidueValuation K b')
def One : Prop := ForAllDyadicData fun K _ _ _ _ D a la => FullHypotheses D a la → ExistsBalancedUnit K a ∨
    SignedSumProduct K a → ¬ SmallDeviations K a → QuadraticDescentData K a
def CrossPairApproximationBound : Prop := ForAllDyadicData fun K F _ _ _ D a la => FullHypotheses D a la →
    ∀ (v j k k' : K) (m : ℝ), 0 < m → ‖v‖ < 1 → ‖j‖ ≤ ‖v‖ →
  StrictLe K (a 1) (secondMinusOne a ^ 2 + algebraMap K F j * secondMinusOne a - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  StrictLe K (a 1) (diffZeroOne a ^ 2 + algebraMap K F j * diffZeroOne a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  Le K (a 1) (normalizedDigitCombo D a la 0 1 - algebraMap K F k * a 0 * a 1) m →
      Le K (a 1) (normalizedDigitCombo D a la 2 3 - algebraMap K F k' * a 2) m →
  v ≠ 0 → ∃ c : K, Le K (a 1) (normalizedDigitCombo D a la 0 2 - algebraMap K F c * a 0 * a 2) (m / ‖v‖)
def IntegralCoordinatesAndHalfRepresentation : Prop := ForAllDyadicData fun K _ _ _ _ D a la => FullHypotheses D a la →
    QuadraticDescentData K a →
  ApproximationData D a la ∧ NearQuadricForm K (a 1) (a 0) (a 1) (a 2) (twoPowNeg (1 / 2))
def SupportPointExcludesSpecialization : Prop := ForAllDyadicData fun K _ _ _ _ D a la => FullHypotheses D a la →
    ExistsResidueValuation K a → ¬ SmallDeviations K a
def LocalRadiusBounds : Prop := ForAllDyadicData fun K _ _ _ _ D a la => FullHypotheses D a la →
    ApproximationData D a la → LocalConfiguration K a (twoPowNeg (1 / 2)) →
  ∃ r < twoPowNeg (1 / 2), LocalConfiguration K a r
def ControlledApproxUpgradeBelowHalf : Prop := ForAllDyadicData fun K _ _ _ _ D a la => FullHypotheses D a la →
    ApproximationData D a la → ∀ r < twoPowNeg (1 / 2), LocalConfiguration K a r →
  LocalConfiguration K a (twoPowNeg (7 / 4))
def PairingCriterionOfControlledApprox : Prop := ForAllDyadicData fun K _ _ _ _ D a la => FullHypotheses D a la →
    ApproximationData D a la → LocalConfiguration K a (twoPowNeg (7 / 4)) →
    OctavicParametrization (pairing_radical_bound a)

def AtlasReductionFromGraphAndDiscriminant : Prop := TranscendentalCoordinateSpec → LabeledRadiusGraphExistence →
    DiophantineExamples.ExistsControlledSquareDecomposition → ComplexExistenceFromVanishingAtlas
def TwoAdicReductionFromCubicAtlases : Prop := padicApproximateLogExists → NormalizedWeierstrassModelTransfer →
    DerivationFlowFromSmoothCubic → UnitDiscriminantAtlasWithChartData → LargeParameterAtlasWithChartData →
    ComplexExistenceFromVanishingAtlas → TwoAdicDerivationAndComplexExistence
def WeightedColumnReductionOfAuxiliaryData : Prop := ExistsOcticWithUniqueSingularRoot.DyadicOcticApproximationBounds →
    ExistsOcticWithUniqueSingularRoot.Choice → ExistsOcticWithUniqueSingularRoot.SelectionNondegeneracy →
    ExistsOcticWithUniqueSingularRoot.OcticMinorNonvanishingAndPlaceRegularity →
    ExistsOcticWithUniqueSingularRoot.UniformGraphDichotomy → ExistsOcticWithUniqueSingularRoot.SubmoduleIterationData →
    NormalizedWeightedColumnReduction
def CoordinateBoundsFromCrossPair : Prop := CrossPairApproximationBound → IntegralCoordinatesAndHalfRepresentation
def SupportPointExclusionReduction : Prop := CrossPairApproximationBound → SupportPointExcludesSpecialization
def PairedQuadraticsFromLocalEstimates : Prop := TranscendentalCoordinateSpec → LocalApproximationFromComplex →
    NormalizedWeightedColumnReduction → One → IntegralCoordinatesAndHalfRepresentation →
    SupportPointExcludesSpecialization → LocalRadiusBounds → ControlledApproxUpgradeBelowHalf →
    PairingCriterionOfControlledApprox → PairingCriterionOfMatchedBasic
def OcticFinitenessFromRepresentation : Prop := DiagonalLowGenusModelReduction → TwoAdicDerivationAndComplexExistence →
    ExistsOcticWithUniqueSingularRoot.OcticMinorNonvanishingAndPlaceRegularity →
    ExistsOcticWithUniqueSingularRoot.RationalFieldDerivationExists → PairingCriterionOfMatchedBasic →
    FiniteNormalizedRationalQuadruples → PrimitiveDiagonalOcticFiniteness

theorem paired_quadratics_of_local_inputs (r : ExistsOcticWithUniqueSingularRoot.DyadicOcticApproximationBounds)
    (c : ExistsOcticWithUniqueSingularRoot.Choice) (t : ExistsOcticWithUniqueSingularRoot.SelectionNondegeneracy)
    (w : ExistsOcticWithUniqueSingularRoot.OcticMinorNonvanishingAndPlaceRegularity) (p :
    ExistsOcticWithUniqueSingularRoot.UniformGraphDichotomy)
    (y : ExistsOcticWithUniqueSingularRoot.SubmoduleIterationData) (h1 : TranscendentalCoordinateSpec) (h2 :
        LocalApproximationFromComplex) (h3 : WeightedColumnReductionOfAuxiliaryData) (h4 : One) (h5 :
        CrossPairApproximationBound) (h6 : CoordinateBoundsFromCrossPair)
    (h7 : SupportPointExclusionReduction) (hMulLe33 : LocalRadiusBounds) (hGrowth : ControlledApproxUpgradeBelowHalf)
        (hAux2 : PairingCriterionOfControlledApprox) (hEleven : PairedQuadraticsFromLocalEstimates) :
        PairingCriterionOfMatchedBasic :=
  hEleven h1 h2 (h3 r c t w p y) h4 (h6 h5) (h7 h5) hMulLe33 hGrowth hAux2

end ArithmeticCore.GaussNorm
