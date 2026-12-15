/- Reading edition
Defines full mod-p Galois image, explicit uniform thresholds over number fields and ℚ, and
implications connecting special linear containment and height bounds to surjectivity.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Real Module
open scoped MatrixGroups Classical

def GaloisImageIsGL {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, IsTorsionBasis W p e ∧ ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v,
    galoisAction W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def fullImageThreshold (c γ d A D : ℕ) : ℕ :=
  exceptionalPrimeThreshold + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
    c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ

def NumberFieldFullImageBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → NoComplexMultiplication W →
    p.Prime → B (finrank ℚ F) (discr F).natAbs < p → ¬ (p : ℤ) ∣ discr F → GaloisImageIsGL W p

def RationalFullImageBound (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 → NoComplexMultiplication W → p.Prime → B < p → GaloisImageIsGL W p

def SLContainmentImpliesFullImage : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    ¬ (p : ℤ) ∣ discr F → GaloisImageContainsSL W p → GaloisImageIsGL W p

def GaloisTorsionReduction : Prop := ThetaTorsionGaloisRealization → ThetaWeightExists → FiniteWeilRepresentation →
    BoundedFundamentalDomainModulus → SLContainmentImpliesFullImage

def HeightInputsImplyFullImageBounds : Prop :=
  ExceptionalPrimeDiscriminantBound → SLContainmentImpliesFullImage → ∀ (c γ : ℕ) (A : ℕ → ℕ), ExceptionalPrimePolynomialBound c γ →
    (∀ d, FieldInequalityAt d (1 / 100) (A d)) → NumberFieldFullImageBound (fun d D => fullImageThreshold c γ d (A d) D) ∧
      RationalFullImageBound (fullImageThreshold c γ 1 (A 1) 1)

def NonintegralJAndCMExample : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    ¬ IsIntegral ℤ (jInv2 W) → NoComplexMultiplication W) ∧ ¬ NoComplexMultiplication (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ)

end ArithmeticResults
