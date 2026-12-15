/- Reading edition
Defines bounded algebraic parameters and polynomial cone equations, then formulates
Ackermann bounds for congruence subgroups, models, translated loci and components.
-/

import P.SpecialSubvarieties.S.ShimuraComponentBoundDefinitions

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q
open Matrix PureShimura2 MixedShimura3 MvPolynomial

def SizeAtMost2 {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R
def HasBoundedAnnihilatingPolynomial (R : ℕ) (η : ℂ) : Prop := ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost2 R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def cone2 (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure ImportedModel (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ MixedShimura3.hermitianDomain2 D μ₀, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → MixedShimura3.Frame2 D μ₀ → ℂ),
    (∀ i, HeightAtMost2 R (χ i) ∧ MixedShimura3.IsForm2 D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, MixedShimura3.IsAdaptedFrame2 D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ cone2 θ (MixedShimura3.hermitianDomain2 D μ₀)
  sep : ∀ μ ∈ MixedShimura3.hermitianDomain2 D μ₀, ∀ μ' ∈ MixedShimura3.hermitianDomain2 D μ₀, cone2 θ {μ} = cone2 θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, MixedShimura2.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Λ) V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ MixedShimura3.hermitianDomain2 D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone2 θ {μ}, eval x P = 0}
  eqn : ∃ ζ, HasBoundedAnnihilatingPolynomial R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost2 R P) ∧ cone2 θ (MixedShimura3.hermitianDomain2 D μ₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def CutOutOverIntegers2 (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, HasBoundedAnnihilatingPolynomial b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, SizeAtMost2 b P) ∧
    S = {μ ∈ MixedShimura3.hermitianDomain2 D μ₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone2 θ {μ}, aeval (fun o => o.elim η x) P = 0}

def Eqns2 (c : ℕ → ℕ) : Prop := ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost2 ω x} →
    CutOutOverIntegers2 D μ₀ θ (c ω) {μ | ∃ γ ∈ Λ, ∃ μ' ∈ MixedShimura3.domain2 D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def HeightsAtMost2 (c : ℕ → ℕ) : Prop := ∀ Γ, Λ ≤ Γ → MixedShimura3.IsArithmeticSubgroup D μ₀ Γ → ∀ V b, MixedShimura2.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) V →
  CutOutOverIntegers2 D μ₀ θ b V → {W | OptimalWithin2 D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin2 D μ₀ Γ V W}.ncard ≤ c b ∧ ∀ W, OptimalWithin2 D μ₀ Γ V W → CutOutOverIntegers2 D μ₀ θ (c b) W

def ackermannBound2 (s : ℕ) : ℕ := ack 26 (s + 1)

def EffectiveMixedShimuraModelForm : Prop := ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ MixedShimura3.periodPoints2 D → Small2 D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), Index2 D μ₀ Λ (ackermannBound2 s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ ImportedModel D μ₀ Λ θ (ackermannBound2 s) ∧
      Eqns2 D μ₀ Λ θ (fun ω => ackermannBound2 (ω + s)) ∧ HeightsAtMost2 D μ₀ Λ θ fun b => ackermannBound2 (b + s)

end ShimuraComponentBounds.Q
