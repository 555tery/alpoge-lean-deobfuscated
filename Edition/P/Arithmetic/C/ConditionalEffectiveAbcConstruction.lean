/- Reading edition
Specializes the vanishing and height constants and combines arithmetic reductions with
computability hypotheses to obtain effective uniform and natural number abc statements.
-/

import P.Arithmetic.V.VanishingThresholdsAndAbcReductions
import P.Arithmetic.N.NumberFieldCoordinateReductionData
import P.Arithmetic.A.AbcHeightStatementsAndReductions
import P.Arithmetic.U.UniformComparisonScaleParameters
import P.Arithmetic.E.ExplicitQuadraticGrowthParameters

namespace ArithmeticCore.E
open HeightElimination

def importedConstantZero : ℕ → ℕ := importedDerivativeConstant UniformDimensionBounds.importedComparisonConstantDiagonal importedAuxiliaryConstant
def explicitTotalBound : ℕ → ℕ → ℕ := totalBound importedConstantZero importedBlockSize F.auxParamThreshold LocalCertificateExistence.mul_integer_log_height_zero_le2 LocalCertificateExistence.basePowerFourBound LocalCertificateExistence.auxiliaryDegreeBound
def baseKernel : ℕ → ℕ := rationalAbcConstant explicitTotalBound

def growthCertificateFamily : Prop := CertificateFamily LocalCertificateExistence.mul_integer_log_height_zero_le2 LocalCertificateExistence.basePowerFourBound LocalCertificateExistence.auxiliaryDegreeBound

section
variable (hD : uniformDimensionComparison UniformDimensionBounds.importedComparisonConstantDiagonal) (hP : uniformRulePrimeRealization importedAuxiliaryConstant) (h₁ : comparisonToRuleCriterion) (h₂ : ruleToCoordinateVanishing) (h₃ : PositivelyHomogeneous) (hO : numberFieldVanishingReduction importedBlockSize)
  (hF : IntegralTupleConstruction F.auxParamThreshold) (hA : nullMembershipStatement) (hc : growthCertificateFamily)
include hD hP h₁ h₂ h₃ hO hF hA hc

theorem height_conductor_bound_explicit (d n : ℕ) : StatementData.FieldInequalityAt d (1 / (n + 1)) (explicitTotalBound d n) :=
  height_bound_of_integer_vanishing (integer_vanishing_of_reductions hD hP h₁ h₂ h₃) hO hF hA hc d n

theorem natural_inequality_explicit (hN : NaturalInequalityReduction) (n : ℕ) : StatementData.AbcInequalityAt (1 / (n + 1)) (baseKernel n) :=
  hN n _ (height_conductor_bound_explicit hD hP h₁ h₂ h₃ hO hF hA hc 1 n)

theorem effective_uniform_and_natural_abc (hComputable10 : Computable UniformDimensionBounds.importedComparisonConstantDiagonal) (modelInst : vanishingThresholdComputability) (hBlockComputable : Computable importedBlockSize) (cF : Computable₂ F.auxParamThreshold)
    (cm : Computable LocalCertificateExistence.basePowerFourBound) (coeffs11 : Computable LocalCertificateExistence.auxiliaryDegreeBound) (hN : NaturalInequalityReduction) : StatementData.EffectiveUniformAbc ∧ StatementData.EffectiveAbc :=
  have hComputable : Computable₂ explicitTotalBound := computable_uniform_height_threshold _ (modelInst.2 _ _ hComputable10 modelInst.1) hBlockComputable cF cm coeffs11
  ⟨⟨explicitTotalBound, hComputable, height_conductor_bound_explicit hD hP h₁ h₂ h₃ hO hF hA hc⟩, baseKernel, computable_rational_abc_constant hComputable, natural_inequality_explicit hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end

end ArithmeticCore.E
