/- Reading edition
Packages the chain of reduction statements into a structure and combines them with
geometry of numbers inputs to derive the explicit final statement and a slope two
consequence under auxiliary parameter estimates.
-/

import P.Arithmetic.F.FlatnessAuxiliaryStatements
import P.Arithmetic.E.ExplicitAbcArithmeticStatements
import P.NumberFields.P.PresentationAndTaylorLiftingImplications

namespace ArithmeticCore.Flat
open ArithmeticCore.NumberFields

structure ExplicitAbcInputs : Prop where
  ring : ConstantTaylorJetClosure
  mapColumn : DifferentAnnihilatesDifferentials
  conductor : TaylorLiftingOfLinearLifts
  hPowerJet : reductionWithScaledTaylorLifting
  element : FlatMultiplierReduction
  arch : ArchimedeanReduction
  place : PlaceReduction
  auxiliaryNumerator2 : TranslateReduction
  params2 : AuxiliaryReduction
  values : ValuesReduction
  identity : WittRemainderIdentity
  wittEvaluationIdentities : EvaluationCompatibility
  formula : FinalAssembly2

theorem final_of_inputs (h : ExplicitAbcInputs) (hc : fractionalIdealApproximation) (hb : fractionalIdealPlaceBounds) (hr : boundedIntegralRemainder) :
    QuadraticParameterReduction :=
  h.formula (h.params2 (h.element (h.hPowerJet h.mapColumn h.conductor) hb) (h.arch hc) (h.place hb hr))
    (h.values h.ring (h.auxiliaryNumerator2 hc)) h.identity h.wittEvaluationIdentities

namespace ExplicitAbc
structure AuxiliaryParameterEstimates : Prop where
  two : ZeroDifferentialGivesConstantTwoJet
  loc : reductionFromSharedHypothesis
  second : SecondWittCoordinateFormulas
  cellsFromWires : HomogeneousPairsFromWittFormulas
  certificateOfLists : InvariantFormsOfGrowthAndDivisibility
  mono : PowerExpansionFromWeightedSpan
  step : SymbolBoundsImplication
  forms2 : ConstraintPolynomialBounds
  base : BasePairReduction
  choice : AuxiliaryPlaceSumBound
  hIndependent2 : CongruencesFromIdealApproximation
  finite : FinitePlaceTripleReduction
  infinite : InfinitePlaceTripleReduction
  sums2 : LocalPlaceBounds
  cover : PeriodCoverReduction
  slope : SlopeTwoFromArithmeticInputs

theorem slope_two_of_inputs (h : ExplicitAbcInputs) (s : AuxiliaryParameterEstimates) (hc : fractionalIdealApproximation) (hb : fractionalIdealPlaceBounds) (hr : boundedIntegralRemainder)
    {E : ℕ} {B : ℕ → ℕ → ℕ} (hE : 2 ≤ E) (hB : ∀ a, 2 ≤ a → uniformGoodPrimeStatement E 2 a (B a)) :
    sourceSlopeTwoWith (slopeTwoConstant fun a => constantFromBound (B (5 * a ^ 2))) E :=
  have loc := s.loc h.mapColumn
  s.slope h.wittEvaluationIdentities (s.base hb)
    (s.cover s.two loc s.choice (s.finite h.ring s.two loc (s.hIndependent2 hc)) (s.infinite h.ring s.two loc hb) s.sums2
      s.forms2 (s.step s.second) s.mono)
    (s.certificateOfLists s.second (s.cellsFromWires s.second)) E _ hE fun a ha =>
      final_of_inputs h hc hb hr E 2 a _ two_pos ha (hB _ (by nlinarith))
end ExplicitAbc

end ArithmeticCore.Flat
