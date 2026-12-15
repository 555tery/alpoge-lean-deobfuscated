/- Reading edition
Defines positive definite forms compatible with integral matrix actions, lattice
separation, independent short vectors and explicit bounds for comparing forms.
-/

import Mathlib

namespace IntegralMatrixReduction

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def quadForm2 (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

def ImportedBelow (c : ℝ) (P Q : Matrix κ κ ℝ) : Prop := ∀ x, quadForm2 P x ≤ c * quadForm2 Q x

structure AdmissibleForm (A : σ → Matrix κ κ ℤ) (adj : σ → σ) (t : ℕ) (P : Matrix κ κ ℝ) : Prop where
  posDef : P.PosDef
  separated : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ quadForm2 P ((↑) ∘ m)
  adjoint : ∀ a, ((A a).map (↑))ᵀ * P = P * (A (adj a)).map (↑)
  bounded : ∀ a x, quadForm2 P ((A a).map (↑) *ᵥ x) ≤ t ^ 2 * quadForm2 P x

def HasShortBasis (ρ : ℕ) (P : Matrix κ κ ℝ) : Prop := ∃ x : Matrix κ κ ℤ, x.det ≠ 0 ∧ ∀ i, quadForm2 P ((↑) ∘ x i) ≤ ρ

def shortVectorValueBound (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def formComparisonBound (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end IntegralMatrixReduction
