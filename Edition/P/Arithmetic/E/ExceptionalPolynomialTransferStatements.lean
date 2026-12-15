/- Reading edition
Defines conditions transferring nonvanishing and spanning to rational specializations
unless the parameter tuple satisfies a polynomial of controlled degree and coefficient
height.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open MvPolynomial StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def NonvanishingSpecialization : Prop := ∀ (γ : Type) [Fintype γ] (s g : ℕ) (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (c : γ → ℚ) (H : ℝ) (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K) (t : Fin s → ℚ) (ϑ : ℚ),
  card γ ≤ g → W.Monic → UnivariateCoefficientBound g W → UnivariateCoefficientBound g f → 1 ≤ H → (∀ k, ht (c k) ≤ H) →
  AlgebraicIndependent ℚ T → evalCoeffPoly (algebraMap ℚ K ∘ c) T Θ W = 0 → Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ c) T Θ W →
  evalCoeffPoly (algebraMap ℚ K ∘ c) T Θ f ≠ 0 → evalCoeffPoly c t ϑ W = 0 →
    HasBoundedRelation (G g) (G g * H) t ∨ evalCoeffPoly c t ϑ f ≠ 0

def SpanningSpecialization : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ)
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ)
  (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K), card σ + r ≤ a → 𝒮.Size2 ρ g → 1 ≤ H →
  (∀ k, ht (c k) ≤ H) → 𝒮.Regular2 c t ϑ → AlgebraicIndependent ℚ T → evalCoeffPoly (algebraMap ℚ K ∘ c) T Θ 𝒮.W = 0 →
  Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ c) T Θ 𝒮.W → ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ)
    (t₀ : Fin s → E) (hRatePos : E) (h : ℝ), (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular2 (algebraMap ℚ E ∘ c) t₀ hRatePos →
    𝒮.TangentDirectionsSpan (algebraMap ℚ E ∘ c) t₀ hRatePos (fun b k => (z b k : E)) →
      HasBoundedRelation (G g) (G g * (H + |h|)) t ∨ 𝒮.TangentDirectionsSpan c t ϑ fun b k => (z b k : ℚ)

def NonvanishingSpecializationAssembly : Prop := ∀ a G, IsGrowthFunction a G → BoundedInverseAtRoot G → QuotientHeightBound G → NonvanishingSpecialization G^[3]
def SpanningSpecializationAssembly : Prop := ∀ a G, IsGrowthFunction a G → NonvanishingSpecialization G^[3] → SpanningSpecialization a G^[6]

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
