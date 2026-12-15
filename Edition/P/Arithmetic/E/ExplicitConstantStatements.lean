/- Reading edition
Specializes abstract estimate statements to the explicit constants, packaging integral
scaling, torsion basis, rank-preserving denominator and its consequences as named
propositions.
-/

import P.Arithmetic.E.ExplicitPolynomialConstants

namespace ArithmeticCore.ExtendedVars.Construction15

def IntegralScalingStatement : Prop := NumberFields.integralScalingOfIdealPlaceBounds

def IntegralScalingWithConst : Prop := NumberFields.IntegralScalingEstimates → NumberFields.integralModelReduction integralScalingConst

def TorsionBasisWithConst : Prop := NumberFields.BoundedIntegralRootLifting torsionBasisConst

def RankPreservingDenominator : Prop := NumberFields.rankPreservationCertificate

def FirstRankConsequenceWithConst : Prop := NumberFields.rankPreservationCertificate → NumberFields.irreducibleReductionBound secondaryScalingBound

def SecondRankConsequenceWithConst : Prop := NumberFields.rankPreservationCertificate → NumberFields.commonDivisorReductionBound totalScalingBound

def ImportedHeightStatement : Prop := NumberFields.nondegenerateReductionAssembly

def IntegralScalingForm : Prop := NumberFields.liftNonvanishingReductionBound scalingDegreeBound

end ArithmeticCore.ExtendedVars.Construction15
