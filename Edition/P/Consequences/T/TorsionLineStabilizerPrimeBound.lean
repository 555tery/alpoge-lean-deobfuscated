/- Reading edition
Defines bounds p ≤ 12[K:F][F:ℚ] when Galois over K stabilizes every p-torsion line of an
elliptic curve, split by whether j is non-integral at some place above p.
-/

module
public import P.Consequences.T.TorsionLineStabilityAndImageThresholds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module
open scoped Classical

def LineStabilizerBoundNonintegralJ : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (jInv2 W)) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 →
      galoisAction W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def TorsionReduction : Prop :=
  TruncatedXAdditionLaw → VariableChangePointEquivalence → GeometricTorsionProductIdentity →
      ThetaTorsionGaloisRealization → ThetaWeightExists → FiniteWeilRepresentation →
    BoundedFundamentalDomainModulus → LineStabilizerBoundNonintegralJ

def LineStabilizerBoundIntegralJ : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 → v.valuation F (jInv2 W) ≤ 1) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 →
      galoisAction W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def LineStabilizerBoundCaseSplit : Prop := LineStabilizerBoundNonintegralJ → LineStabilizerBoundIntegralJ → PrimeBoundOfStableTorsionLines

end ArithmeticResults
