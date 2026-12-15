/- Reading edition
Packages arithmetic encoding, conductor, Taylor jet and shift flag hypotheses and combines
them to establish existence of weighted presentations over number fields.
-/

import P.NumberFields.W.WeightedTaylorShiftStatements

namespace ArithmeticCore.NumberFields

structure WeightedPresentationInputs : Prop where
  code : boundedTraceFrameStatement
  numerator7 : traceDualMultiplierStatement
  denominator : SimultaneousIntegralApproximation
  finite : boundedResidueLiftStatement
  infinite : boundedFrameDecompositionStatement
  kernel : integerKernelApproximationStatement
  jacobianMatrix : boundedPresentationReduction
  dual_final_assembly : weightedPolynomialEstimates
  extend : translatedPresentationExtension
  value : weightedValueLiftStatement
  generators : boundedKernelGeneratorsReduction
  result : differentLinearLiftReduction
  conductor : scaledJetSurjectivityStatement
  maximal : maximalIdealGeneratorsStatement
  base17 : localKernelGeneratorsReduction
  power : taylorVanishingReduction
  symbol : leadingJetLiftReduction
  germs : approximateJetLiftReduction
  jets : exactJetLiftReduction
  integral3 : distinguishedCoordinateStatement
  normal : boundedShearExistenceStatement
  inverse : shearInverseStatement
  parameter : smallCoordinateSolutionStatement
  small : boundedRepresentativesReduction
  monomial : representativeCoefficientsStatement
  shift : boundedTaylorShiftReduction
  order : monomialRankingAndCountStatement
  flag : taylorShiftFlagReduction
  construct_replicated_shift_flag : repeatedVariableShiftFlagStatement
  presentation : shiftedPresentationReduction
  data : weightedPresentationReduction

theorem weighted_presentation_of_inputs (h : WeightedPresentationInputs) : weightedPresentationStatement :=
  have result := h.result h.dual_final_assembly h.value
  h.data (h.presentation (h.jacobianMatrix h.code h.numerator7 h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.value
    result h.integral3
    (h.flag h.conductor
      (h.jets h.dual_final_assembly (h.symbol h.dual_final_assembly h.value (h.generators h.dual_final_assembly h.value) result
        (h.power (h.base17 h.maximal))) (h.germs h.dual_final_assembly))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.construct_replicated_shift_flag

end ArithmeticCore.NumberFields
