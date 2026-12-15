/- Reading edition
Defines explicit degree and height constants for Fourier systems and formulates
homogeneous dependence, dominated coordinate relations and logarithmic height comparison
over number fields.
-/

import Mathlib

namespace HeightConstants

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def fourierMonomial (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def HasFourierExpansion (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * fourierMonomial d ξ) (F ξ)

def IsSumOfRootsOfUnity {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def HasBoundedFourierExpansion (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, HasFourierExpansion H a F ∧ ∀ d, IsSumOfRootsOfUnity ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  hCard19 : Fintype.card σ ≤ B
  cardBound3 : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  hSiegel4 : reduced ⊆ domain
  hPeriodShift : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  exists_bound_comp_null_form : ∀ s i, HasBoundedFourierExpansion domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ compositeMap ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' compositeMap
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ compositeMap ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' compositeMap
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def cone2 : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def HasCompactRatioSuperlevels (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def IsProjectiveImmersion (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def algebraic_dependence_degree (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def relationMonomialCountBound (B : ℕ) : ℕ := (algebraic_dependence_degree B + 1) ^ (B + 1)

def dependenceHeightBound (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * algebraic_dependence_degree B + 2) ^ (2 * B * algebraic_dependence_degree B) * (relationMonomialCountBound B + 1)) ^ 3 ^ relationMonomialCountBound B

def logHeightComparisonConstant (B : ℕ) : ℕ := relationMonomialCountBound B + dependenceHeightBound B * B

def HomogeneousLinearImageRelation : Prop := ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (algebraic_dependence_degree B) ∧ ∀ p ∈ X.cone2, eval (L p) P = 0

def DominatedCoordinateRelation : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.IsProjectiveImmersion y → X.HasCompactRatioSuperlevels y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (algebraic_dependence_degree B) ∧
      G.coeff (Finsupp.single none (algebraic_dependence_degree B)) ≠ 0 ∧ ∀ p ∈ X.cone2, eval (fun o => p (o.elim f y)) G = 0

def CoordinateLogHeightComparison : Prop := ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B → X.IsProjectiveImmersion y →
  (∀ j, X.HasCompactRatioSuperlevels y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J → L) (w : κ → L),
    ∀ p ∈ X.cone2, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + logHeightComparisonConstant B * finrank ℚ L

end HeightConstants
