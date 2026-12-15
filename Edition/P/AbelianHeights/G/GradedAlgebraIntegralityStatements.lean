/- Reading edition
Defines statements for ℤ-graded domains whose nonzero homogeneous elements are units. Such
rings are integrally closed, and homogeneous components of integral elements stay integral
over graded subalgebras. Both statements are then combined.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

def gradedComponentsIntegralStatement : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜] (S : Subalgebra k A),
    (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
    ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

def gradedUnitsIntegrallyClosedStatement : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) → (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A

def gradedIntegralityStatement : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) →
    (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A ∧ ∀ S : Subalgebra k A,
      (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
        ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

theorem graded_integrality_of_parts (h₁ : gradedComponentsIntegralStatement)
    (h₂ : gradedUnitsIntegrallyClosedStatement) : gradedIntegralityStatement := by
  intro k A _ _ _ _ _ 𝒜 _ hu h1
  exact ⟨h₂ k A 𝒜 hu h1, fun S hS => h₁ k A 𝒜 S hS⟩

end ArithmeticCore.AbelianHeights2.Growth4
