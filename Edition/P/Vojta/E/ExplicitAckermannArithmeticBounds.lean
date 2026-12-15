/- Reading edition
Defines two packages of arithmetic estimates, explicit Ackermann growth functions, and
statements asserting their computability and the corresponding estimates above each growth
threshold.
-/

module
public import P.Vojta.A.ArithmeticBoundsGrowthAssembly
public import P.Vojta.E.EffectiveSpecializationHeightReductions
public import P.AdditionalResults.J.JacobianMinorHeightBound

@[expose] public section

namespace ArithmeticCore.V.Main7
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs SubstMap HeightTransfer2 Compatibility

structure WeakArithmeticEstimates (G : ℕ → ℕ) : Prop where
  height_bounds_of_growth_lift : Inputs G
  all : EffectiveHeightBounds2 G
  rational_tangent_bound_of_growth : TwoVarietyStatement G
  firstStep2 : SpecialisedFrameBound G
  groupData2 : ImportedModelRelationBound G
  product : TransferCertificate.PeriodTransferForDegrees G fun _ => True
  next : RegularStateReduction G
  hEtaleAux : Field.FieldGenusBound G
  baseStep2 : polynomialFamilyBounds G
  localProp : PolynomialSystemEstimate G
  slot_optional_label_card_le : SystemReduction G
  homogenizeOn : ExceptionalOfGridBoundaryExceptional G
  hSections5 : Lang2.ImplicitDerivativeHeightBound G
  lang : Lang2.SpecializationHeightWithDiscriminant G (growthValue G)

def ShiftedDimensionBounds (G : ℕ → ℕ) : Prop := ∀ d, HeightFunctions.MatrixHeightBound d (fun n => G (n + d)) fun n => G (n + d)

structure StrongArithmeticEstimates (G : ℕ → ℕ) : Prop where
  weak : WeakArithmeticEstimates G
  toChartAtlas : Local2 G
  adjoin : Good G → HoldsAbove (jump2^[2] G) (RationalExtensionExistence G)
  free : CoordinateRowTransformBound G fun _ => True
  pole : RationalRowTransformBound G
  expTower : CutoffBound G
  all : CombinedArithmeticBounds G
  rational_tangent_bound_of_growth : RationalTangentPlaceSumBound G
  firstStep2 : AdmissiblePairPlaceSumBound G
  auxiliaryValue2 : ShiftedDimensionBounds G
  lang : Lang2.NormalizedSpecializationHeightBound G G
  alg_of_size_finite_card_le2 : BoundedAlgebraicElementCount G
  firstProp : AlgebraicRootSizeBound G
  secondProp : MinimalPolynomialSizeBound G
  transfer : ValuationToAbsoluteValueTransfer G
  kernel : SmallKernelVectorBound G
  relative : RegularPointHeightBound G
  push : AuxPolynomialForTranscendenceBasis G

def weakAckermannBound (g : ℕ) : ℕ := ack 13 (g + 5)

def strongAckermannBound : ℕ → ℕ := jump2^[10] fun b => ack (4 * b + 21) (b + 5)

def ShiftedBoundsOfSystemReduction : Prop := CenteredGaussianCombinations.IsCenteredGaussian → ∀ G G', Lift G G' → RationalTangentPlaceSumBound G → SystemReduction G →
  ExceptionalOfGridBoundaryExceptional G → ShiftedDimensionBounds G'
def WeakExplicitBoundStatement : Prop := Good weakAckermannBound ∧ Computable weakAckermannBound ∧ HoldsAbove weakAckermannBound WeakArithmeticEstimates
def StrongExplicitBoundStatement : Prop := Good strongAckermannBound ∧ Computable strongAckermannBound ∧ HoldsAbove strongAckermannBound StrongArithmeticEstimates

end ArithmeticCore.V.Main7
