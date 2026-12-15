/- Reading edition
Combines many supplied modular, theta, character sum, torsion and uniformization inputs to
conclude a height or radical bound, a height bound statement, and a uniform prime bound
together.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults

theorem main_bounds_of_modular_inputs (hThreshold6 : ThetaWeightExists) (hWeil : FiniteWeilRepresentation) (hMod :
    ThetaEtaTransformationAndExpansion)
    (hLevel4 : LevelOneDiscriminantExpansion) (hLargePrime : ModularValueBoundOfExpansion) (hGaloisCompat :
        ModularValueGaloisCompatibility) (hCompat28 : EisensteinFormsWithGaloisAction)
    (hThetaInput : BoundedFundamentalDomainModulus) (hImported5 : ThetaRealizationOfModularData) (hIndependence2 :
        SparseQuadraticCharacterIndependence)
    (hFinalInput2 : SumNonvanishingOfIndependence) (hSupport26 : JPoleNonvanishingOfModularBounds) (hSum2 :
        JPoleBoundOfTorsionData) (hMainApp : AnisotropicQuadraticBoxCount)
    (hAmbiguity : MatrixCoefficientAmbiguityBound) (hConcentration : UnaryThetaConcentrationBounds) (hCuspNonvanishing :
        CuspNonvanishingOfThetaEstimates)
    (hTheta18 : CyclotomicAlternativeOfThetaData) (hOrder2 : LocalBoundsOfTorsionRealization) (hSplit14 : RadicalAlternativeOfLocalBounds)
    (hEffectiveHeight : ConsequencesOfRadicalAlternative) (hReduce9 : TruncatedXAdditionLaw) (hLocal8 :
        TorsionProductValuationBounds) (hTorsionProd : GeometricTorsionProductIdentity)
    (hUniformization4 : ComplexUniformization3) (hFinal19 : VariableChangePointEquivalence) :
    heightOrRadicalBound ∧ heightBoundStatement ∧ uniformPrimeBound := by
  have hIntegral49 := hLargePrime hLevel4
  have hTransformData := hImported5 hGaloisCompat hCompat28 hMod hUniformization4 hTorsionProd
  have truncatedSupportFiber := hSupport26 (hFinalInput2 hIndependence2) hMod hIntegral49
  have hAuxBound17 := hSum2 hReduce9 hFinal19 hTorsionProd hTransformData hThreshold6 hWeil hThetaInput
  have hCx := hCuspNonvanishing hMainApp hAmbiguity hConcentration
  have hThetaData2 := hTheta18 hThreshold6 hWeil hMod hIntegral49 hGaloisCompat hThetaInput hTransformData
      truncatedSupportFiber hAuxBound17 hCx
  have hSplitData := hSplit14 hThetaData2 (hOrder2 hLocal8 hTorsionProd hFinal19 hTransformData hThreshold6 hWeil hThetaInput)
  exact ⟨hSplitData, hEffectiveHeight hSplitData⟩

end ArithmeticCore.ExtendedVars.RationalPlaces
