/- Reading edition
Defines the rational curve y² = x³ − x and states how a geometric torsion product identity
would imply Cartan normalizer containment for primes p ≡ 3 modulo 4.
-/

module
public import P.Consequences.C.CartanImageHeightBoundStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults

def gaussianCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

def GaussianCurveCartanImage : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → HasCartanNormalizerImage gaussianCurve p

def GaussianCartanImageFromTorsion : Prop := GeometricTorsionProductIdentity → GaussianCurveCartanImage

end ArithmeticCore.ExtendedVars.RationalPlaces
