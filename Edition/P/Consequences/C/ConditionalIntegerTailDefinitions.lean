/- Reading edition
Defines an entropy-weighted conditional tail functional, the combined absolute tail
probability, and hypotheses on signed conditional medians and entropy after observing a
sum.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.IntegerTailDefinitions
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ α β γ : Type}

def tailWeight (p : ℝ) : ℝ := p - p * Real.log p

def totalAbsTailProb (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) (R : ℝ) : ℝ :=
  μ₁.hProb2 (fun ω => R < |(X ω : ℝ)|) + μ₂.hProb2 (fun ω => R < |(Y ω : ℝ)|)

def conditionalTailWeight (μ : FiniteDistribution Ω₁) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (R : ℝ) : ℝ :=
  ∑ s ∈ ({1, -1} : Finset ℤ), ∑ l ∈ μ.supp.image lam, μ.hProb2 (fun ω => lam ω = l) *
    tailWeight (μ.hProb2 (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.hProb2 (fun ω => lam ω = l))

def TailContractionHypotheses (ε : ℝ) (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ →
    ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ) : Prop :=
  μ₁.IsProbability ∧ μ₂.IsProbability ∧
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.hProb2 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.hProb2 fun ω => lam ω = l) ∧
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.hProb2 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.hProb2 fun ω => mu ω = l) ∧
  (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W)

end ArithmeticResults.SumProduct2.IntegerTailDefinitions
