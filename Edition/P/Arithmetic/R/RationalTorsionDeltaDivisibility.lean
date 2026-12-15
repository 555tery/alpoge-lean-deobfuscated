/- Reading edition
States that full rational p-torsion with p ≥ 5 forces the discriminant valuation to be
divisible by 3 at integral-j places coprime to 6p.
-/

module
public import P.Arithmetic.T.TorsionFieldAndDivisibilityStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults IsDedekindDomain NumberField
open scoped Classical

def TorsionRationalDeltaThreeDivisible : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    (∀ (T : ArithmeticResults.GeometricPoints W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      galoisAction W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ projectiveVanishingOrder w (jInv2 W) → 3 ∣ projectiveVanishingOrder w W.Δ

def TorsionDiscriminantOrderDivisibility : Prop := GeometricTorsionProductIdentity → VariableChangePointEquivalence →
    TorsionRationalDeltaThreeDivisible

def CartanDiscriminantOrderDivisibility : Prop :=
  TorsionRationalDeltaThreeDivisible → TorsionFieldGalois → NormalizerOrderThreeTrivial → ThetaTorsionGaloisRealization →
      ThetaWeightExists →
    FiniteWeilRepresentation → BoundedFundamentalDomainModulus → CartanImageDeltaThreeDivisible

end ArithmeticCore.ExtendedVars.RationalPlaces
