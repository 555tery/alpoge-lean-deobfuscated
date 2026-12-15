/- Reading edition
Defines monomials with coordinate weights one and k, together with Fourier systems
carrying null coordinates, forms, and exponential upper and lower estimates.
-/

import P.AdditionalResults.E.ExplicitFourierSystemHeightConstants

namespace HeightConstants

inductive IsWeightedMonomial {α β : Type} (k : ℕ) : ℕ → ((α → ℂ) → (β → ℂ) → ℂ) → Prop
  | one : IsWeightedMonomial k 0 fun _ _ => 1
  | left (a : α) : IsWeightedMonomial k 1 fun x _ => x a
  | right (b : β) : IsWeightedMonomial k k fun _ z => z b
  | mul {m n : ℕ} {F G : (α → ℂ) → (β → ℂ) → ℂ} :
      IsWeightedMonomial k m F → IsWeightedMonomial k n G → IsWeightedMonomial k (m + n) fun x z => F x z * G x z

structure WeightedSystem2 (σ α β S : Type) [Fintype σ] [Fintype α] [Fintype β] (k : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  null : S → (σ → ℂ) → α → ℂ
  form : S → (σ → ℂ) → β → ℂ
  size : (σ → ℂ) → ℝ
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  hSiegel4 : reduced ⊆ domain
  hPeriodShift : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  hasBoundedFourierExpansion_null : ∀ s a, ∃ B, HasBoundedFourierExpansion domain B fun ξ => null s ξ a
  hasBoundedFourierExpansion_frame : ∀ s b, ∃ B, HasBoundedFourierExpansion domain B fun ξ => form s ξ b
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ compositeMap ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' compositeMap ∧
    form s ξ = c ^ k • form s' compositeMap
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ compositeMap ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' compositeMap ∧
    form s ξ = c ^ k • form s' compositeMap
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖null s ξ a‖ ≤ C) ∧ ∀ b, ‖form s ξ b‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, ∃ a, 1 / 2 ≤ ‖null s ξ a‖
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ K ⊆ domain ∧ ∀ ξ ∈ reduced, size ξ ≤ r → ξ ∈ K
  phaseBound : ∀ s, ∀ ξ ∈ reduced, ∀ (c : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => null s (ξ + t • v) a) (c * null s ξ a) 0) → v = 0

namespace WeightedSystem2

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] {k : ℕ} (X : WeightedSystem2 σ α β S k)

def HasBaseDecay {γ : Type} (χ : γ → α) (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s, ∀ ξ ∈ X.reduced, ∃ c, ‖X.null s ξ (χ c)‖ ≤ C * Real.exp (-(t * X.size ξ))

def HasExponentialLowerBound {κ : Type} (G : κ → (α → ℂ) → (β → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced, ∃ j, c * Real.exp (-(r * X.size ξ)) ≤ ‖G j (X.null s ξ) (X.form s ξ)‖

end WeightedSystem2

end HeightConstants
