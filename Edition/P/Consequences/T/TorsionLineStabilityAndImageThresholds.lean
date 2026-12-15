/- Reading edition
Defines a prime bound from Galois stability of torsion lines and implications linking
height or radical estimates to thresholds for large Galois images.
-/

module
public import P.Consequences.E.ExplicitFullGaloisImageCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Real Module
open scoped Classical

def PrimeBoundOfStableTorsionLines : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : GeometricPoints W, p • T = 0 →
      galoisAction W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def StableLinePrimeBoundOfThetaInputs : Prop :=
  TruncatedXAdditionLaw → VariableChangePointEquivalence → GeometricTorsionProductIdentity →
      ThetaTorsionGaloisRealization → ThetaWeightExists → FiniteWeilRepresentation →
    BoundedFundamentalDomainModulus → PrimeBoundOfStableTorsionLines

def SmallJHeightOrRadicalOfSmallImage : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    hugePrimeThreshold ≤ p → 720 * finrank ℚ F < p → ¬ GaloisImageContainsSL W p →
      ht (jInv2 W) ≤ log p ^ 21 ∨ logarithmicRadical2 (jInv2 W / 1728) ≤ 47 / 48 * ht (jInv2 W) + log p ^ 4

def JHeightOrRadicalOfImageEstimates : Prop :=
  GeometricTorsionProductIdentity → GLTwoSubgroupDichotomy → PrimeToPSubgroupClassification → TorsionLocalHeightBound →
      InertiaActionOfDiscriminantOrder → NumberFieldHeights →
    StableLinePairHeightOrAuxiliary → PrimeBoundOfStableTorsionLines → heightOrRadicalBound →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ GaloisImageContainsSL W p → logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + 80) →
      SmallJHeightOrRadicalOfSmallImage

def FullImageThresholdsOfJHeightOrRadical : Prop :=
  SmallJHeightOrRadicalOfSmallImage → SLContainmentImpliesFullImage → ∀ (c γ : ℕ) (A : ℕ → ℕ), 360 ≤ c → 1 ≤ γ →
    ExceptionalPrimePolynomialBound c γ → (∀ d, FieldInequalityAt d (1 / 100) (A d)) →
      NumberFieldFullImageBound (fun d D => fullImageThreshold c γ d (A d) D) ∧
        RationalFullImageBound (fullImageThreshold c γ 1 (A 1) 1)

end ArithmeticResults
