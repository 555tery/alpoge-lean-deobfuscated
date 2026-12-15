/- Reading edition
States that any two embeddings of an algebraic extension of ℚ into ℂ differ by a field
automorphism of ℂ, and that theta modularity yields integral modular forms.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def EmbeddingsDifferByAutomorphism : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] (σ₁ σ₂ : L →+* ℂ),
    ∃ τ : ℂ ≃+* ℂ, ∀ x, τ (σ₁ x) = σ₂ x

def ThetaEtaModularFormWithExpansion : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → ∀ x : Fin 3 → ZMod p,
      ∃ f : ModularForm (Gamma p) k, (∀ τ, f τ = etaTwist κ s τ x) ∧
        (∀ m, ∃ a : ℤ, (qExpansion p f).coeff m = a) ∧
        (∀ m < (n + s * p) / 24, (qExpansion p f).coeff m = 0) ∧
        (qExpansion p f).coeff ((n + s * p) / 24) =
          ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def ThetaEtaConstructionOfTransformation : Prop := ThetaEtaTransformationAndExpansion → ThetaEtaModularFormWithExpansion

end ArithmeticCore.ExtendedVars.RationalPlaces
