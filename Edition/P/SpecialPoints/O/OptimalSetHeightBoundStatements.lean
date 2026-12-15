/- Reading edition
Formulates uniform bounds on the number and defining equations of optimal subsets,
including polynomial bounds for coordinate ratios in dimension zero.
-/

import P.SpecialPoints.I.IntegerEquationsForHermitianDomains

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2 MvPolynomial

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Frame2 L J₀ → ℂ)

def EffectiveOptimalSubvarietyBounds (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), level2 L J₀ M ≤ Γ → Γ ≤ level2 L J₀ 1 → ∀ V, Closed2 L J₀ Γ V → ∀ b, CutOutOverIntegers2 L J₀ θ b V →
    {W | Optimal2 L J₀ Γ V W}.Finite ∧ {W | Optimal2 L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, Optimal2 L J₀ Γ V W →
        CutOutOverIntegers2 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ cone2 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost2 (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def EffectiveMixedShimuraModelForm : Prop := everyAtom fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → Frame2 L J₀ →
    ℂ), ∃ ζ, ImportedModel L J₀ θ M (ackermannBound2 s) ζ ∧
  UniformCoordinateBounds L J₀ θ M ζ (SampleDomain n (ackermannBound2 (ackermannBound2 s))) (ackermannBound2
      (ackermannBound2 s)) ∧ Eqns2 L J₀ θ M (fun ω => ackermannBound2 (ω + s)) ∧
    EffectiveOptimalSubvarietyBounds L J₀ θ M fun b => ackermannBound2^[12] (b + s)

end PureShimuraBounds2
