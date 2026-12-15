/- Reading edition
States weight bounds for inverse numerators, denominators and relations, product and
quotient coefficient bounds, Taylor vanishing on locally vanishing polynomials, and
pullback linearity, unit value and thickening properties of the Taylor operator.
-/

module
public import P.Arithmetic.Q.QuotientWittFamilyTaylorOperator

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.Core

def HasTruncatedInverseIdentity : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  WittCoeffAgreement n (D * wittInverseNumerator n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def HasInverseNumeratorWeightBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (JetCoeffIndex K n ι)),
  (∀ j < n, D.coeff j ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittInverseNumerator n D).coeff j ∈ weightAtMost p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittInverseNumerator n D).coeff j ∈ weightAtMost p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def RelationCoeffWeightBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (evaluatedDenominator p K n (β := β) den).coeff j ∈ weightAtMost p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ weightAtMost p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def HasWittProductCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) (i : κ)
  (Z : WittVector p (JetCoeffIndex K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ positiveFilteredSpan p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def HasQuotientCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (graphSubstitution2 p K n den num (.inr l)).coeff j ∈
      positiveFilteredSpan p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * weightAtMost p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def QuotientCoeffBoundOfWeightBounds : Prop := HasInverseNumeratorWeightBounds → RelationCoeffWeightBound → HasWittProductCoeffBound → HasQuotientCoeffBound

def HasClearedTaylorVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : JetCoeffIndex K n (α ⊕ β)),
  0 < n → denominatorFrobeniusPower p K n (β := β) den ≠ 0 → A ∈ weightAtMost p _ K 1 b → VanishesOnGraph p K n den num A →
  ∑ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b, D p K I A * ((evaluatedDenominator p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - frobeniusWeight2 p I)) * ev K _ (graphSubstitution2 p K n den num) (monomial I 1)) = 0

def TaylorVanishingOfInverseIdentity : Prop := HasTruncatedInverseIdentity → HasClearedTaylorVanishing

def HasTaylorPullbackLinearity : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : JetCoeffIndex K n α) (A : JetCoeffIndex K n (α ⊕ β)),
  taylorOperator2 p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * taylorOperator2 p K n den num t A

def HasTaylorValueAtOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  taylorOperator2 p K n den num t 1 = denominatorFrobeniusPower p K n (β := β) den ^ (n * t)

def TaylorOperatorWeightBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : JetCoeffIndex K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weightAtMost p _ K τ γ →
    taylorOperator2 p K n den num t A ∈ weightAtMost p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def TaylorOperatorReduction : Prop := HasInverseNumeratorWeightBounds → RelationCoeffWeightBound → TaylorOperatorWeightBound

def HasTaylorThickeningBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → denominatorFrobeniusPower p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : JetCoeffIndex K n (α ⊕ β)), t ≤ b → A ∈ weightAtMost p _ K 1 b → VanishesOnGraph p K n den num A →
    denominatorFrobeniusPower p K n (β := β) den ^ (n * (b - t)) * taylorOperator2 p K n den num t A ∈
      squareThickening p K n t b (rel p K n den num) * weightAtMost p _ K 1 (b + n * c * b : ℕ)

def TaylorThickeningOfCoeffBounds : Prop := HasClearedTaylorVanishing → HasQuotientCoeffBound → RelationCoeffWeightBound → HasTaylorThickeningBound

end ArithmeticCore.UniformSelection.IsSplitGadget
