/- Reading edition
Combines comparison, vanishing, factorization, growth, computability, and rational height
and radical hypotheses to derive three forms of effective abc.
-/

import P.Arithmetic.C.ComparisonAndThresholdHypothesisAliases
import P.Arithmetic.R.RationalHeightAndRadicalStatements
import P.Arithmetic.C.ComputableIterationAndPowerTowers
import P.Arithmetic.C.ComputableDegreeAndHeightBounds

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore ArithmeticCore.E ArithmeticCore.HeightElimination

theorem threshold_reduction_of_height_and_radical (hH : RationalHeightFormula) (hV : PrimeNormValuationCriterion) (hI : PrimeNormInjective) (hN : RadicalBoundOfPrimeNormLaws) (hQ : NaturalInequalityOfHeightAndRadical) : NaturalInequalityReduction :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h

theorem effective_abc_forms_of_hypotheses (hD : uniformDimensionComparison UniformDimensionBounds.importedComparisonConstantDiagonal) (hP : uniformRulePrimeRealization importedAuxiliaryConstant) (h₁ : comparisonToRuleCriterion) (h₂ : ruleToCoordinateVanishing) (h₃ : PositivelyHomogeneous)
    (hO : numberFieldVanishingReduction importedBlockSize) (hF : IntegralTupleConstruction F.auxParamThreshold) (hA : nullMembershipStatement) (hc : growthCertificateFamily)
    (hComputable8 : comparisonHypothesis) (xC : thresholdComputability) (cm : Computable LocalCertificateExistence.basePowerFourBound) (coeffs11 : Computable LocalCertificateExistence.auxiliaryDegreeBound)
    (hH : RationalHeightFormula) (hV : PrimeNormValuationCriterion) (hI : PrimeNormInjective) (hN : RadicalBoundOfPrimeNormLaws) (hQ : NaturalInequalityOfHeightAndRadical) :
    StatementData.EffectiveUniformAbc ∧ StatementData.EffectiveAbc ∧ StatementData.WeakEffectiveUniformAbc :=
  have h := effective_uniform_and_natural_abc hD hP h₁ h₂ h₃ hO hF hA hc hComputable8 xC (computable_transfer_bound primrec_two_nat_pow computable_nat_arithmetic)
    (computable_factorization_bound primrec_two_nat_pow computable_nat_arithmetic) cm coeffs11 (threshold_reduction_of_height_and_radical hH hV hI hN hQ)
  ⟨h.1, h.2, weak_effective_of_effective_uniform h.1⟩

end ArithmeticCore.E.AdmissibleBounds
