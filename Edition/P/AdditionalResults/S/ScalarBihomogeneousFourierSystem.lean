/- Reading edition
Defines a Fourier system with a scalar form of bidegree (k, m) and combines its powers
with products of base and fibre coordinates.
-/

import P.AdditionalResults.E.ExplicitFourierSystemHeightConstants

namespace HeightConstants

structure ScalarBihomogeneousSystem (σ α β γ S : Type) [Fintype σ] [Fintype α] [Fintype β] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → ℂ
  denominator : σ →₀ ℕ
  map19 : γ → α
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  hSiegel4 : reduced ⊆ domain
  hPeriodShift : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  leftFourier : ∀ s a, ∃ B, HasBoundedFourierExpansion domain B fun ξ => base s ξ a
  rightFourier : ∀ s b, ∃ B, HasBoundedFourierExpansion domain B fun ξ => fourierMonomial denominator ξ * fibre s ξ b
  hasBoundedFourierExpansion_frame : ∀ s, ∃ B, HasBoundedFourierExpansion domain B fun ξ => fourierMonomial denominator ξ ^ m * form s ξ
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ compositeMap ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' compositeMap ∧
    fibre s ξ = d • fibre s' compositeMap ∧ form s ξ = c ^ k * d ^ m * form s' compositeMap
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ compositeMap ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' compositeMap ∧
    fibre s ξ = d • fibre s' compositeMap ∧ form s ξ = c ^ k * d ^ m * form s' compositeMap
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ‖form s ξ‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ domain ∧
    ∀ s, ∀ ξ ∈ reduced, (∀ c, δ ≤ ‖base s ξ (map19 c)‖) → ξ ∈ K
  nonempty4 : ∃ s, ∃ ξ ∈ domain, ∀ c, base s ξ (map19 c) ≠ 0
  phaseBound : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

noncomputable def ScalarBihomogeneousSystem.abelian_unit_and_product_data {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] {k m : ℕ}
    (X : ScalarBihomogeneousSystem σ α β γ S k m) (K L e : ℕ) (s : S) (ξ : σ → ℂ) (o : Option ((Fin K → α) × (Fin L → β))) : ℂ :=
  fourierMonomial X.denominator ξ ^ L *
    o.elim (X.form s ξ ^ e) fun u => (∏ i, X.base s ξ (u.1 i)) * ∏ i, X.fibre s ξ (u.2 i)

end HeightConstants
