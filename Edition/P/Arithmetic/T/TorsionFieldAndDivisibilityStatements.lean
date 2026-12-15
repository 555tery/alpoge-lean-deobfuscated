/- Reading edition
States Galois torsion fields, normalizer element triviality, divisibility of j-pole orders
by p, a radical height bound and discriminant valuation divisibility for curves with
Cartan normalizer image.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults StatementData IsDedekindDomain NumberField Real Matrix
open scoped MatrixGroups Classical

def TorsionFieldGalois : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        σ ∈ L.fixingSubgroup ↔ ∀ T : ArithmeticResults.GeometricPoints W, p • T = 0 → galoisAction W σ T = T

def TorsionCoordinateFieldConstruction : Prop := GeometricTorsionProductIdentity → TorsionFieldGalois

def NormalizerUnipotentTrivial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), IsAnisotropicTraceless J →
    (g * J = J * g ∨ g * J = -(J * g)) → g ^ p = 1 → g = 1

def NormalizerOrderThreeTrivial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 3 = 1 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), IsAnisotropicTraceless J →
    g.det = 1 → (g * J = J * g ∨ g * J = -(J * g)) → g ^ 3 = 1 → g = 1

def JPoleOrderDivisibleByP : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → HasCartanNormalizerImage W p → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 →
      projectiveVanishingOrder w (jInv2 W) < 0 → (p : ℤ) ∣ projectiveVanishingOrder w (jInv2 W)

def TorsionFieldValuationTransfer : Prop :=
  TorsionProductValuationBounds → GeometricTorsionProductIdentity → TorsionFieldGalois → NormalizerUnipotentTrivial →
      JPoleOrderDivisibleByP

def LogRadicalHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (p : ℕ), p.Prime →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 → projectiveVanishingOrder w x < 0 →
        (p : ℤ) ∣ projectiveVanishingOrder w x) →
      logDenominatorRadical x ≤ 1 / p * ht x + log p

def RationalTorsionDeltaTwelveDivisible : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ (T : ArithmeticResults.GeometricPoints W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      galoisAction W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ projectiveVanishingOrder w (jInv2 W) → (12 : ℤ) ∣ projectiveVanishingOrder w W.Δ

def CartanImageDeltaThreeDivisible : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → HasCartanNormalizerImage W p → p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F),
      w.valuation F (6 * p : F) = 1 → 0 ≤ projectiveVanishingOrder w (jInv2 W) → 3 ∣ projectiveVanishingOrder w W.Δ

def CartanDeltaDivisibilityAssembly : Prop :=
  RationalTorsionDeltaTwelveDivisible → TorsionFieldGalois → NormalizerOrderThreeTrivial → ThetaTorsionGaloisRealization →
      ThetaWeightExists →
    FiniteWeilRepresentation → BoundedFundamentalDomainModulus → CartanImageDeltaThreeDivisible

end ArithmeticCore.ExtendedVars.RationalPlaces
