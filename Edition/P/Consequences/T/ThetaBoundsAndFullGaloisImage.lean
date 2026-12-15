/- Reading edition
Combines theta and torsion estimates to obtain a height or radical bound, assembles
exceptional prime estimates and derives explicit full image thresholds over number fields
and ℚ.
-/

module
public import P.Consequences.T.TorsionLineStabilityAndImageThresholds
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

@[expose] public section

namespace ArithmeticResults

open StatementData EllipticTorsionTheory

theorem theta_realization_and_height_or_radical (hκ : ThetaWeightExists) (hρ : FiniteWeilRepresentation) (hM :
    ThetaEtaTransformationAndExpansion)
    (hL : LevelOneDiscriminantExpansion) (hI : ModularValueBoundOfExpansion) (hC : ModularValueGaloisCompatibility)
        (hT : EisensteinFormsWithGaloisAction)
    (hE : BoundedFundamentalDomainModulus) (hG : ThetaRealizationOfModularData) (hχ :
        SparseQuadraticCharacterIndependence) (hV : SumNonvanishingOfIndependence)
    (hF : JPoleNonvanishingOfModularBounds) (hP : JPoleBoundOfTorsionData) (hB : AnisotropicQuadraticBoxCount)
        (hW : MatrixCoefficientAmbiguityBound)
    (hU : UnaryThetaConcentrationBounds) (hA : CuspNonvanishingOfThetaEstimates) (hθ : CyclotomicAlternativeOfThetaData)
        (hN : LocalBoundsOfTorsionRealization)
    (hR : RadicalAlternativeOfLocalBounds) (loop : TruncatedXAdditionLaw) (change : VariableChangePointEquivalence)
        (basis : GeometricTorsionProductIdentity)
    (group : ComplexUniformization3) (ratio : TorsionProductValuationBounds) : ThetaTorsionGaloisRealization ∧ heightOrRadicalBound :=
  have hg := hG hC hT hM group basis
  ⟨hg, hR (hθ hκ hρ hM (hI hL) hC hE hg (hF (hV hχ) hM (hI hL)) (hP loop change basis hg hκ hρ hE)
    (hA hB hW hU)) (hN ratio basis change hg hκ hρ hE)⟩

theorem explicit_exceptional_prime_estimates (hS : GaloisImageReduction) (hM : TorsionDataFromUniformization) (hN : NormalizerExclusion)
    (hE : ExceptionalPrimeBound) (hI : NonarchimedeanTorsionXBound2) (hΛ : WeierstrassPBounds) (hH : HalfPeriodSecondDerivativeBounds)
    (hC : ComplexTorsionBoundFromPeriods) (hD : ValueBoundsFromTorsionEstimates) (hV : LineHeightFromValueBounds)
        (hR : OrthonormalColumnBasis)
    (hF : IndependentSumsFromRankBound) (hP : WeierstrassDerivativePolynomials) (hIndexJ :
        DerivativeBoundFromPolynomialValues) (hL : AuxiliaryFunctionConstruction)
    (strip : StripInterpolation) (additional_joint_input_proof : DiskInterpolationBound) (hSineProduct :
        SineProductBounds) (box : PigeonholeSmallCombination)
    (hA : TranscendenceParameterChoice) (zero : VanishingOrderSubgroupBound) (exists_uniform_multiplier_of_lifts :
        CompatiblePeriodPairExists) (short : LatticePeriodLowerBound)
    (group : ComplexUniformization3) (basis : GeometricTorsionProductIdentity) (dichotomy : GLTwoSubgroupDichotomy)
    (dickson : PrimeToPSubgroupClassification) : ExplicitPrimeBoundConjunction :=
  have hd := hD group short hH hI (hC exists_uniform_multiplier_of_lifts group short hΛ hH)
  hE (hM exists_uniform_multiplier_of_lifts group basis (hS dichotomy dickson))
    (hL hΛ short hd (hV hH hd) (hF hR hΛ) (hIndexJ hP hd) (hA strip additional_joint_input_proof (hSineProduct hΛ) box) zero) hN

theorem full_image_bounds_of_height_conductor (hS : FullImageThresholdsOfJHeightOrRadical) (hI : SmallJHeightOrRadicalOfSmallImage)
    (hF : SLContainmentImpliesFullImage) (hE : ExplicitPrimeBoundConjunction) (A : ℕ → ℕ) (hA : ∀ d,
        FieldInequalityAt d (1 / 100) (A d)) :
    NumberFieldFullImageBound (fun d D => fullImageThreshold (10 ^ 700) 120 d (A d) D) ∧
      RationalFullImageBound (fullImageThreshold (10 ^ 700) 120 1 (A 1) 1) :=
  hS hI hF _ _ A (le_trans (by norm_num : 360 ≤ 10 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (by norm_num) hE.1 hA

end ArithmeticResults
