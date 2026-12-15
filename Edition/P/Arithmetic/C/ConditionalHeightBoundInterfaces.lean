/- Reading edition
Defines implications connecting tangent minor height bounds to a Jacobian condition and
integral point bounds to the existence of weighted curve height bounds.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice
public import P.Vojta.A.ArithmeticHeightConjectureForms
public import P.Consequences.I.IntegralPointCountingInputs

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

def JacobianEstimate : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ), ArithmeticCore.V.Vojta.TangentMinorHeightBound e C → BinaryJacobianDeterminantBound

def WeightedHeightOfIntegralPointBound : Prop := ∀ K : ℕ → ℕ, ArithmeticResults.IntegralPointCounting.IntegralPointBound K → IntegralPointBoundOffPolynomialCurves

end ArithmeticCore.Deduction2.BinaryValues2
