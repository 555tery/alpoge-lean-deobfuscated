/- Reading edition
Defines a model structure for theta functions on a congruence subgroup with modular forms,
separation and polynomial equations, plus counting bounds, and asserts such models exist
uniformly.
-/

import P.SpecialPoints.P.PeriodRepresentationCountingBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2 MvPolynomial

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Frame2 L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

structure ProjectiveModel2 (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm2 L J₀ Γ k (θ i)) ∧
    ∀ j f, IsForm2 L J₀ Γ (k * j) f → ∀ x ∈ cone2 L J₀ θ (hermitianDomain2 L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IsAdaptedFrame2 L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone2 L J₀ θ (hermitianDomain2 L J₀)
  sep : ∀ J ∈ hermitianDomain2 L J₀, ∀ J' ∈ hermitianDomain2 L J₀, cone2 L J₀ θ {J} = cone2 L J₀ θ {J'} → ∃ γ ∈ Γ, J' = act2 γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost2 R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost2 R P) ∧ cone2 L J₀ θ (hermitianDomain2 L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def ModelBound2 (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, Closed2 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree2 D K ∧ ζ ∈ K ∧ CutOutOverField2 L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree2 D K → ζ ∈ K → CutOutOverField2 L J₀ θ K δ V →
      FewOptimal2 L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def existsModelWithBounds : Prop := everyAtom fun {n} L J₀ M s => ∀ Γ, Index2 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ), ∃ ζ,
  ProjectiveModel2 L J₀ θ (Γ ⊓ level2 L J₀ M) (ackermannBound2 s) ζ ∧ ModelBound2 L J₀ θ Γ ζ (SampleDomain n
      (ackermannBound2 (ackermannBound2 s))) (ackermannBound2 (ackermannBound2 s)) ∧
    orbitClosureBounds L J₀ θ M fun ω => ackermannBound2 (ω + ackermannBound2 s)

end PureShimuraBounds2
