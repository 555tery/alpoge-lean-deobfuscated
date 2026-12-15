/- Reading edition
Defines uniform counting bounds for auxiliary theta families with rationality data and
orbit closure bounds for subsets, then packages both as consequences of an imported model
hypothesis.
-/

import P.SpecialPoints.I.IntegerEquationsForHermitianDomains

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Frame2 L J₀ → ℂ)

structure PeriodRepresentation (Γ : Subgroup (GL (Fin n) ℤ)) {r' : ℕ} (Θ : Fin r' → Frame2 L J₀ → ℂ) (K : Set ℂ) (s : ℕ) : Prop where
  form : ∃ k ≤ s, ∀ i, IsForm2 L J₀ Γ k (Θ i)
  sep : ∀ J ∈ hermitianDomain2 L J₀, ∀ J' ∈ hermitianDomain2 L J₀, cone2 L J₀ Θ {J} = cone2 L J₀ Θ {J'} → ∃ γ ∈ Γ, J' = act2 γ J
  rat : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ J ∈ hermitianDomain2 L J₀, ∃ J' ∈ hermitianDomain2 L J₀,
    (σ ∘ ·) '' cone2 L J₀ θ {J} = cone2 L J₀ θ {J'} ∧ (σ ∘ ·) '' cone2 L J₀ Θ {J} = cone2 L J₀ Θ {J'}

def uniformCountingBound (M s : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ, Index2 L J₀ Γ s → ∀ V, Closed2 L J₀ Γ V → ∀ (r' : ℕ) (Θ : Fin r' → Frame2 L J₀ → ℂ) (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
    0 < e → FinitelyGeneratedOfDegree2 D K → ζ ∈ K → PeriodRepresentation L J₀ θ (Γ ⊓ level2 L J₀ M) Θ K s →
        CutOutOverField2 L J₀ Θ K δ V →
      FewOptimal2 L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def orbitClosureBounds (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ, IsArithmeticSubgroup L J₀ Γ → ∀ S, let Z := {J | ∃ γ ∈ level2 L J₀ M, ∃ J' ∈ S, J = act2 γ J'}
    (∀ ω : ℕ, ComplexityAtMost2 L J₀ Γ ω S → CutOutOverIntegers2 L J₀ θ (c ω) Z) ∧
      ∀ V W, Optimal2 L J₀ Γ V W → IsLeast {S | IsSpecialSet L J₀ Γ S ∧ W ⊆ S} S → Comp2 L J₀ Γ W (V ∩ Z)

def OrderedLevels : Prop := everyAtom fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ) ζ, ImportedModel L J₀ θ M s ζ →
  uniformCountingBound L J₀ θ M s ζ (SampleDomain n (ackermannBound2 s)) (ackermannBound2 s) ∧
      orbitClosureBounds L J₀ θ M fun ω => ackermannBound2 (ω + s)

def AdmissibleCondition : Prop := everyAtom fun L J₀ M s => ∀ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ) ζ, ImportedModel L J₀ θ M s ζ →
  ∀ Γ, IsArithmeticSubgroup L J₀ Γ → ∀ V, Closed2 L J₀ Γ V → ∃ (s' r' : ℕ) (Θ : Fin r' → Frame2 L J₀ →
      ℂ) (δ D : ℕ) (K : IntermediateField ℚ ℂ),
    FinitelyGeneratedOfDegree2 D K ∧ ζ ∈ K ∧ PeriodRepresentation L J₀ θ (Γ ⊓ level2 L J₀ M) Θ K s' ∧ CutOutOverField2 L J₀ Θ K δ V

end PureShimuraBounds2
