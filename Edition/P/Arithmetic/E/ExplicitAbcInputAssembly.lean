/- Reading edition
Collects the established arithmetic, approximation, auxiliary data, evaluation and
assembly results into the complete structure of explicit abc inputs.
-/

import P.Arithmetic.E.ExplicitAbcAssembly
import P.NumberFields.S.SurjectiveEvaluationAndTaylorLifting
import P.NumberFields.C.ConstantTaylorJetClosure
import P.NumberFields.D.DifferentAnnihilatesKaehlerDifferentials
import P.NumberFields.S.ScaledTaylorLiftingByDerivations
import P.Arithmetic.F.FlatMultiplierFromDifferentPowers
import P.Arithmetic.A.ArchimedeanSmallCombination
import P.Arithmetic.B.BalancedIdealPlaceReduction
import P.Arithmetic.S.SmallTranslateViaIdealApproximation
import P.Arithmetic.A.AuxiliaryDataFromFlatMultipliers
import P.Arithmetic.S.ScaledValuesFromSmallTranslates
import P.Arithmetic.W.WittRemainderIdentity
import P.Arithmetic.W.WittSymbolEvaluationCompatibility
import P.Arithmetic.P.PeriodFormulaFinalAssembly

namespace ArithmeticCore.Flat
open ArithmeticCore.NumberFields

theorem explicit_abc_inputs : ExplicitAbcInputs where
  ring := constant_taylor_jet_closure
  mapColumn := different_annihilates_differentials
  conductor := taylor_generation_cubic_scaling
  hPowerJet := reduction_with_scaled_taylor_lifting
  element := flat_multiplier_reduction
  arch := small_archimedean_combination
  place := place_reduction
  auxiliaryNumerator2 := translate_reduction
  params2 := auxiliary_reduction
  values := values_reduction
  identity := witt_remainder_identity
  wittEvaluationIdentities := evaluation_compatibility
  formula := final_assembly2

end ArithmeticCore.Flat
