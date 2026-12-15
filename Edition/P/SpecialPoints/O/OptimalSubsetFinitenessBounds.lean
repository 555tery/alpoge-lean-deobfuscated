/- Reading edition
Defines finiteness and complexity bounds for optimal subsets of cut-out sets, including
algebraicity of coordinate ratios in dimension zero, and asserts models with all such
bounds exist.
-/

import P.SpecialPoints.T.ThetaModelWithCountingBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2 MvPolynomial

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Frame2 L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def optimalSubsetBounds (c : ℕ → ℕ) : Prop :=
  ∀ V, Closed2 L J₀ Γ V → ∀ b, CutOutOverIntegers2 L J₀ θ b V →
    {W | Optimal2 L J₀ Γ V W}.Finite ∧ {W | Optimal2 L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, Optimal2 L J₀ Γ V W →
        CutOutOverIntegers2 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ cone2 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost2 (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def existsModelWithFullBounds : Prop := everyAtom fun {n} L J₀ M s => ∀ Γ, Index2 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ), ∃ ζ,
  ProjectiveModel2 L J₀ θ (Γ ⊓ level2 L J₀ M) (ackermannBound2 s) ζ ∧ ModelBound2 L J₀ θ Γ ζ (SampleDomain n
      (ackermannBound2 (ackermannBound2 s))) (ackermannBound2 (ackermannBound2 s)) ∧
    orbitClosureBounds L J₀ θ M (fun ω => ackermannBound2 (ω + ackermannBound2 s)) ∧ optimalSubsetBounds L J₀ θ Γ fun b =>
        ackermannBound2^[12] (b + s)

end PureShimuraBounds2
