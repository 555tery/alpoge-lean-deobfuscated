/- Reading edition
Combines bounded relation data, vanishing assignments and auxiliary estimates to derive
the factorization statement, then reduces its hypotheses to arithmetic inputs.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications
import P.Arithmetic.R.RelationDegreeAndHouseBounds
import P.Arithmetic.L.LogHouseClosureProperties
import P.Arithmetic.M.MinkowskiSmallIdealElement
import P.Arithmetic.I.IdealMultiplicityClassDecomposition
import P.Arithmetic.S.SplitElementIntoPowerProducts
import P.Arithmetic.B.BoundedIntegralBezoutRelations

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

theorem factorization_of_bounded_relation_data (hInputData2 : ShearedFormDataExists) (hHeightEstimates : ShearedConstraintVanishing) (hB : ShearedFormHeightAndNormBounds) (hN : ShearedValueAndFactorBounds)
    (hL : LeadNormLowerBound) (hA : IndeterminateLogHouseBound) : IntegralTupleConstruction factorizationConstant := by
  intro F _ _ d q r K' hd hq hr G hG hsq B hB0 hCoeffBound a b hb hab hPowLe
  subst hd
  obtain ⟨R, hR⟩ := hInputData2 F q r G B a b hq hr hG hsq hB0 hCoeffBound hb hab
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hAuxBound, hGrowth, hAux2⟩ := hB F q r G B a b R hq hr hB0 hR hPowLe
  obtain ⟨n1, hFirstBound4, sampleDegrees, hPeriod2⟩ := hN F q r G B a b R hq hr hB0 hR hPowLe
  refine ⟨StatementData.ht ((a : F) / b), R.tripleForm G, R.scaleInt, R.intCoeff2, R.denInt, R.scaledLeadingCoefficient G,
    logNorm2 (R.value2 G) / finrank ℚ F, R.constraintValues G K', le_rfl, ?_⟩
  have hle : (0 : ℝ) ≤ factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B) := by
    have : (1 : ℝ) ≤ onePlusLogAbsDiscriminant F := one_le_lD2 F
    positivity
  exact {
    rel := hHeightEstimates F q r K' G B a b R hR
    baseData20 := hR.baseData20
    coeff := h1
    additional_joint_input_proof := ⟨R.baseInt, R.leftPoly, R.rightPoly, rfl, hR.additional_joint_input_proof⟩
    ne := ⟨hR.nonzero3.1, hR.nonzero3.2.1, hR.nonzero3.2.2.1, h7, h6⟩
    const := ⟨h2, h3, h4, h5⟩
    small := ⟨hle, hPowLe⟩
    point := ⟨hAuxBound, hGrowth⟩
    norm_a := hAux2
    mean := ⟨n1, hFirstBound4⟩
    beta := sampleDegrees
    core := hPeriod2
    lead := hL F q r K' G B a b R hq hr hB0 hR hPowLe
    all := hA F q r K' G B a b R hq hr hB0 hR hPowLe }

theorem factorization_of_components (hComparison2 : SmallIntegralRepresentatives) (hPL : InfinitePlaceLowerBound) (hSC : BoundedGoodShearExists)
    (hSA : ShearIdentities) (hSBasic : ShearPreservesSquarefree) (hCAux7 : ShearCoeffLogHouseBound) (hDiscr3 : BinaryFormBezoutHeightBound) (hTS : ProjectiveLossInvariance)
    (hSetup14 : ShearLossInvariance) (hFStep : PowerBalancingFactors) (hSplitData : EvaluationRadicalBound) (hPartition4 : HomogeneousEvalLogHouseBound)
    (hPAux : BoundedShearFromCoordinateBounds) (hRE : RelationDataFromShearAndBezout) (hHeightEstimates : ShearedConstraintVanishing) (hB : ShearedFormHeightAndNormBounds) (hN : ValueBoundsFromEvalAndSize)
    (hL : LeadNormBoundFromIntegralSize) (hA : IndeterminateBoundsFromEvalAndSize) : IntegralTupleConstruction factorizationConstant :=
  factorization_of_bounded_relation_data
    (hRE (hPAux hComparison2 hPL hSC hSA hCAux7 log_house_properties2) hDiscr3 hSA hSBasic hTS hSetup14 hFStep hSplitData (split_of_power_decomposition power_factorization_log_bound minkowski_small_ideal_element log_house_properties2) exists_bounded_integral_representative)
    hHeightEstimates hB (hN hPartition4 log_house_properties2) (hL log_house_properties2) (hA hPartition4 log_house_properties2)

end ArithmeticCore.Gadget
