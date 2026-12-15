/- Reading edition
Defines the two exponential parameter inequalities and the joint computability requirement
for certificate depth and parameter elimination bounds.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialGrowthParameters

@[expose] public section

namespace ArithmeticCore.Gadget.LocalCertificateExistence

def AuxiliaryPowerBounds : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ firstPowerExponent q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((firstPowerExponent q + 1) * 2) ≤ 2 ^ secondPowerExponent q

def ComputableAuxiliaryBounds : Prop := ∀ q : ℕ, Computable (certificateDepth q) ∧ Computable (certificateSizeBound q)

end ArithmeticCore.Gadget.LocalCertificateExistence
