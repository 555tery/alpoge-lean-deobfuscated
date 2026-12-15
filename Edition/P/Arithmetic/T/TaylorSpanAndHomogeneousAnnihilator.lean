/- Reading edition
States weight bounds for spans of Taylor derivatives, local divisibility by lifted
Frobenius powers, membership of pulled-back derivatives in that span, and existence of a
nonzero homogeneous polynomial landing in a given module.
-/

module
public import P.Arithmetic.T.TruncatedTaylorOperatorSpec
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.Core

def RelationWittPolynomialDegreeBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = evalWittPolynomial p K (wittVariables p (fun _ : α ⊕ β => n) K) (F l)

def TaylorSpanWeightBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : JetCoeffIndex K n (α ⊕ β) →ₗ[K] JetCoeffIndex K n (α ⊕ β))
  (k θ a : ℕ) (P : JetCoeffIndex K n (α ⊕ β)), TaylorOperatorSpec p K n den num T k θ → P ∈ weightAtMost p _ K 1 k →
  (∀ k' : ℕ, taylorSpanWeight n k θ a ≤ k' → iterateTransform p K n T θ a P ≤ weightAtMost p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ weightAtMost p _ K τ γ →
    iterateTransform p K n T θ a P ≤ weightAtMost p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))

def LocalDivisibilityByLift : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : JetCoeffIndex K n (α ⊕ β) →ₗ[K] JetCoeffIndex K n (α ⊕ β)) (P R : JetCoeffIndex K n (α ⊕ β)) (u₀ : α),
  RelationWittPolynomialDegreeBound → QuantitativeInputs → ArithmeticCore.UniformSelection.HasSmallRelation3.TaylorSpanEstimate → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → denominatorFrobeniusPower p K n (β := β) den ≠ 0 → TaylorOperatorSpec p K n den num T k θ →
  P ∈ weightAtMost p _ K 1 k → R ∈ weightAtMost p _ K 1 k → VanishesOnGraph p K n den num (P - leftVariableFrobeniusPower p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, pullbackExponent n k θ a ≤ E → taylorSpanBound n k θ a + k * E ≤ k' →
  ∀ X ∈ iterateTransform p K n T θ a P, ∃ B ∈ weightAtMost p _ K 1 k', leftVariableFrobeniusPower p K n (β := β) u₀ ^ a * B ∈ weightAtMost p _ K 1 k' ∧
    denominatorFrobeniusPower p K n (β := β) den ^ E * (X - leftVariableFrobeniusPower p K n (β := β) u₀ ^ a * B) ∈
      relationSpace p K n k' (rel p K n den num) * weightAtMost p _ K 1 k'

def PulledDerivativesInSpan : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : JetCoeffIndex K n (α ⊕ β) →ₗ[K] JetCoeffIndex K n (α ⊕ β)) (P : JetCoeffIndex K n (α ⊕ β)) (Q : JetCoeffIndex K n σ) (γ : ℝ)
  (A : JetCoeffIndex K n α) (j : ℕ), RelationWittPolynomialDegreeBound → QuantitativeInputs → ArithmeticCore.UniformSelection.HasSmallRelation3.TaylorSpanEstimate → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → denominatorFrobeniusPower p K n (β := β) den ≠ 0 →
  TaylorOperatorSpec p K n den num T k θ → P ∈ weightAtMost p _ K 1 k → j ≤ k → Q ∈ exactWeight p _ K 1 γ → γ ≤ k → A ∈ weightAtMost p _ K 1 k →
  VanishesOnGraph p K n den num (denominatorFrobeniusPower p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, clearedExponent2 n k θ a ≤ E → clearedDegree n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : WittMultiIndex fun _ : σ => n, indexWeight p 1 I ≤ (θ : ℝ) - 1 →
    denominatorFrobeniusPower p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (iterateTransform p K n T θ a P ⊔ relationSpace p K n k₂ (rel p K n den num)) * weightAtMost p _ K 1 k₁

def HomogeneousAnnihilatorExists : Prop := ∀ s n k θ a κ : ℕ, BoundedFrobeniusLiftInDerivativeIdeal (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (JetCoeffIndex K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : JetCoeffIndex K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → HasInjectivePullbackProperties p K n →
  Q ≠ 0 → Q ∈ exactWeight p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : WittMultiIndex fun _ : σ => n, indexWeight p 1 I ≤ (θ : ℝ) - 1 →
    denominatorFrobeniusPower p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * weightAtMost p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    denominatorFrobeniusPower p K n (β := β) den ^ E * wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * weightAtMost p _ K 1 k₂

end ArithmeticCore.UniformSelection.IsSplitGadget
