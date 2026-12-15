/- Reading edition
Defines the truncated Witt inverse numerator, weighted index sets, a denominator-clearing
map, the span of low-weight derivatives of a power, a Taylor operator specification, and
explicit exponent and degree bounds.
-/

module
public import P.Arithmetic.Q.QuantitativeWittRelationInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

def wittInverseNumerator {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def frobeniusWeight2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : WittMultiIndex dep) : ℕ := Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) I

def indicesWeightAtMost (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (WittMultiIndex dep) :=
  (finite_index_weight_le (p := p) (dep := dep) b).toFinset

def indicesWeightBelow (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (WittMultiIndex dep) :=
  (indicesWeightAtMost p dep t).filter fun I => indexWeight p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def clearWittDenominator {ζ : Type} (k : ℕ) (R : JetCoeffIndex K n ζ) : JetCoeffIndex K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((wittVariables p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - frobeniusWeight2 p a)) *
    ev K _ (fun w => wittVariables p (fun _ : Option ζ => n) K (some w) * wittInverseNumerator n (wittVariables p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def iterateTransform {ι : Type} (T : JetCoeffIndex K n ι →ₗ[K] JetCoeffIndex K n ι) (θ a : ℕ) (P : JetCoeffIndex K n ι) : Submodule K (JetCoeffIndex K n ι) :=
  Submodule.span K {x | ∃ I : WittMultiIndex fun _ : ι => n, indexWeight p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

structure TaylorOperatorSpec (T : JetCoeffIndex K n (α ⊕ β) →ₗ[K] JetCoeffIndex K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = denominatorFrobeniusPower p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weightAtMost p _ K τ γ →
    T A ∈ weightAtMost p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  squareThickening : ∀ (b : ℕ) A, θ ≤ b → A ∈ weightAtMost p _ K 1 b → VanishesOnGraph p K n den num A →
    denominatorFrobeniusPower p K n (β := β) den ^ (n * (b - θ)) * T A ∈ squareThickening p K n θ b (rel p K n den num) * weightAtMost p _ K 1 (b + n * c * b : ℕ)
end

def wittDimensionBound (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def pullbackExponent (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def taylorSpanBound (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def clearedExponent2 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def clearedDegree (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def taylorSpanWeight (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def BoundedFrobeniusLiftInDerivativeIdeal (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : CoordPolynomial K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ exactWeight p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ wittFrobeniusSubstitution p dep K h ∈ derivativeIdeal p (2 * S) Q

end ArithmeticCore.UniformSelection.IsSplitGadget
