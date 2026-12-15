/- Reading edition
Defines analytic, local, Galois and counting estimates together with the implications
connecting them to exceptional j-height bounds and large radical image thresholds.
-/

module

public import P.Consequences.E.EffectiveExceptionalGaloisImageBounds

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

def latticeDiscriminantConstant : ℕ := 2 ^ 51

def torsionProductConstant : ℕ := 2 ^ 62

def IntegerPairInverseNormSumBound : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ ≤ 25

def LatticeDiscriminantUpperBound (C : ℕ) : Prop :=
  ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def LatticeBoundFromIntegerPairSum : Prop := IntegerPairInverseNormSumBound → LatticeDiscriminantUpperBound latticeDiscriminantConstant

def ComplexTorsionProductLowerBound (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p →
      1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖normalizedTorsionProduct W p T‖

def ComplexProductBoundFromPeriods : Prop :=
  CompatiblePeriodPairExists → CyclicTorsionDiscriminantIdentity → LatticeDiscriminantUpperBound latticeDiscriminantConstant →
      LatticePeriodLowerBound →
    ComplexTorsionProductLowerBound torsionProductConstant

def EmbeddedTorsionProductLowerBound2 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : GeometricPoints W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ (jInv2 W)‖ * ‖σ ρ‖

def EmbeddedProductBoundFromComplex : Prop :=
  NormalizedTorsionProductMap → ∀ C : ℕ, ComplexTorsionProductLowerBound C → EmbeddedTorsionProductLowerBound2 C

def TorsionProductRadicalBound (B C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, TorsionProductValuationAt p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ (B : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      logDenominatorRadical j ≤ 2 / (p + 1) * ht j + C

def TorsionRadicalFromHeightFormulas : Prop := NumberFieldOrderAndHeightFormulas →
    TorsionProductRadicalBound torsionProductConstant baseHeightConstant

def PoleOrderRadicalBound (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), projectiveVanishingOrder v j < 0 → (p : ℤ) ∣ projectiveVanishingOrder v j ∨
      -((p : ℤ) ^ 2 - 1) * projectiveVanishingOrder v j ≤ 12 * projectiveVanishingOrder v (p : F)) →
      logDenominatorRadical j ≤ 1 / p * ht j + C

def PoleRadicalFromHeightFormulas : Prop := NumberFieldOrderAndHeightFormulas → PoleOrderRadicalBound baseHeightConstant

def StableCyclicRadicalBound (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : GeometricPoints W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, galoisAction W σ T ∈ AddSubgroup.zmultiples T) →
      logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + C

def PrimeToPTorsionFieldRadicalBound (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 → galoisAction W σ T = T) →
      logDenominatorRadical (jInv2 W) ≤ 1 / p * ht (jInv2 W) + C

def ExceptionalRadicalFromGaloisCases : Prop :=
  TorsionBasisGaloisRepresentation → FiniteSetKernelGaloisExtension → GeometricTorsionProductIdentity → GLTwoSubgroupDichotomy →
    ∀ C : ℕ, StableCyclicRadicalBound C → PrimeToPTorsionFieldRadicalBound C → ExceptionalJDenominatorRadicalBound C

def ExceptionalHeightFromJointEstimate : Prop :=
  ExceptionalJDenominatorRadicalBound baseHeightConstant → TameConductorComparison → ∀ A : ℕ → ℕ → ℕ,
    (∀ d, UniformJointHeightEstimate d (1 / 3600) (A d 3599)) → ExceptionalJConductorHeightBound (exceptionalJHeightConstant A)

def ExceptionalHeightFromConductorBound : Prop :=
  ∀ A : ℕ → ℕ → ℕ, ExceptionalJConductorHeightBound (exceptionalJHeightConstant A) → UniformJHeightBound2 (linearHeightBound A)

def BoundedPolynomialFromHeight : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (H : ℕ) (x : F), ht x ≤ H →
    HasBoundedAnnihilatingPolynomial2 (finrank ℚ F) (exponentialCoefficientBound (finrank ℚ F) H) x

def PolynomialBoundFromHeightFormulas : Prop := NumberFieldOrderAndHeightFormulas → BoundedPolynomialFromHeight

def BoundedPolynomialRootCount : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d c : ℕ),
    {x : F | HasBoundedAnnihilatingPolynomial2 d c x}.encard ≤ coefficientCountBound d c

def ConductorBoundOfUnitInvariant : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → IntegralAt2 v W → v.valuation F W.Δ = 1 ∨ v.valuation F W.c₄ = 1 → condExp2 v W ≤ 1

def CoprimeConductorSupportZero : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → logConductorTwoSupport (W.baseChange ℚ) = 0

def CoprimeSupportZeroFromUnitBound : Prop := ConductorBoundOfUnitInvariant → CoprimeConductorSupportZero

def IntegralBoundsFromExceptionalHeight : Prop :=
  CoprimeConductorSupportZero → ∀ B : ℕ → ℕ, ExceptionalJConductorHeightBound B → ExceptionalIntegralInvariantBound (3 ^ B 1)

def LargeImageFromIntegralBounds : Prop :=
  ∀ M : ℕ, ExceptionalIntegralInvariantBound M → LargeRadicalGaloisImageBound (M + 1)

def LargeImageFromInvariantPowerBound : Prop :=
  ReducedRationalRadicalAndHeightBounds → ExceptionalJDenominatorRadicalBound baseHeightConstant → ∀ k : ℕ,
      1 ≤ k → ExplicitInvariantPowerBound (1 / 83) k →
    LargeRadicalGaloisImageBound (invariantPowerThreshold k + 1)

end ArithmeticResults.EllipticArithmetic
