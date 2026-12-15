/- Reading edition
Defines bounded integer equations with an algebraic parameter on coordinate cones and
formulates their relation to complexity bounds and optimal intersection components.
-/

import P.SpecialPoints.E.EffectiveZilberPinkFormulations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2 MvPolynomial

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Frame2 L J₀ → ℂ)

def CutOutOverIntegers2 (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost2 b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, SizeAtMost2 b P) ∧
      S = {J ∈ hermitianDomain2 L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone2 L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}

def Eqns2 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), level2 L J₀ M ≤ Γ → Γ ≤ level2 L J₀ 1 → ∀ S, (∀ ω : ℕ, ComplexityAtMost2 L J₀ Γ ω S →
      CutOutOverIntegers2 L J₀ θ (c ω) S) ∧
    ∀ V W, Optimal2 L J₀ Γ V W → IsLeast {S | IsSpecialSet L J₀ Γ S ∧ W ⊆ S} S → Comp2 L J₀ Γ W (V ∩ S)

def EffectiveImportedModelExistence : Prop := everyAtom fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → Frame2 L J₀ →
    ℂ), ∃ ζ, ImportedModel L J₀ θ M (ackermannBound2 s) ζ ∧
  UniformCoordinateBounds L J₀ θ M ζ (SampleDomain n (ackermannBound2 (ackermannBound2 s))) (ackermannBound2
      (ackermannBound2 s)) ∧ Eqns2 L J₀ θ M fun ω => ackermannBound2 (ω + s)

end PureShimuraBounds2
