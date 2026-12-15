/- Reading edition
Defines signature (2,n) integral quadratic forms, their period cone, arithmetic and
congruence subgroups, weighted invariant forms and special subdomains, then states
Zilber–Pink for arithmetic and congruence groups.
-/

import P.SpecialSubvarieties.A.AbstractZilberPinkFramework

set_option autoImplicit false
noncomputable section
namespace Siegel4.Uniformity2
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (X : Set (Fin m → ℂ)) (Γ : Subgroup (GL (Fin m) ℤ))

def bilinearForm (z w : Fin m → ℂ) : ℂ := z ⬝ᵥ Q.map (Int.cast : ℤ → ℂ) *ᵥ w

def IsSignatureTwo : Prop := ∃ (P : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ), P.det ≠ 0 ∧
  Pᵀ * Q.map (Int.cast : ℤ → ℚ) * P = diagonal d ∧ ∀ i, if i.1 < 2 then d i < 0 else 0 < d i

def cone2 : Set (Fin m → ℂ) := {z | bilinearForm Q z z = 0 ∧ (bilinearForm Q z (star z)).re < 0}

def intMatrixAction (γ : GL (Fin m) ℤ) (z : Fin m → ℂ) : Fin m → ℂ := γ.1.map (Int.cast : ℤ → ℂ) *ᵥ z

def IsStabilizing (γ : GL (Fin m) ℤ) : Prop := γ.1ᵀ * Q * γ.1 = Q ∧ intMatrixAction γ '' X = X

def IsArithmeticSubgroup : Prop :=
  (∀ γ ∈ Γ, IsStabilizing Q X γ) ∧ ∃ F : Finset (GL (Fin m) ℤ), ∀ γ, IsStabilizing Q X γ → ∃ γ' ∈ F, γ'⁻¹ * γ ∈ Γ

def IsCongruenceSubgroup : Prop :=
  (∀ γ ∈ Γ, IsStabilizing Q X γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ, IsStabilizing Q X γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

structure IsForm2 (k : ℕ) (F : (Fin m → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ F X
  hom : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X, t ^ k * F (t • z) = F z
  inv : ∀ γ ∈ Γ, ∀ z ∈ X, F (intMatrixAction γ z) = F z
  poly_growth : ∃ (C : ℝ) (N : ℕ), ∀ z ∈ X, bilinearForm Q z (star z) = -1 → ‖F z‖ ≤ C * ‖z‖ ^ N

def forms2 : Set ((Fin m → ℂ) → ℂ) := {F | ∃ k, IsForm2 Q X Γ k F}

def IsComplexStructureAt (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.map ofReal *ᵥ z = I • z ∧ ∀ v : Fin m → ℝ, bilinearForm Q z (fun i => v i) = 0 → A *ᵥ v = 0

def domain2 (𝔨 : LieSubalgebra ℚ (Matrix (Fin m) (Fin m) ℚ)) : Set (Fin m → ℂ) :=
  {z ∈ X | ∃ A ∈ Submodule.span ℝ ((fun A : Matrix (Fin m) (Fin m) ℚ => A.map (Rat.cast : ℚ → ℝ)) ''
    (𝔨 : Set (Matrix (Fin m) (Fin m) ℚ))), IsComplexStructureAt Q z A}

def Eqv (z z' : Fin m → ℂ) : Prop := ∃ γ ∈ Γ, ∃ t : ℂ, t ≠ 0 ∧ z' = t • intMatrixAction γ z

def IsSpecialSet (S : Set (Fin m → ℂ)) : Prop :=
  ∃ 𝔨, (domain2 Q X 𝔨).Nonempty ∧ S = hull2 (Eqv Γ) (domain2 Q X 𝔨)

def ZilberPink2 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), IsSignatureTwo Q → ∀ z₀ ∈ cone2 Q, ∀ X, X = connectedComponentIn (cone2 Q) z₀ →
    ∀ Γ, IsArithmeticSubgroup Q X Γ → ZilberPinkHolds2 X (forms2 Q X Γ) (IsSpecialSet Q X Γ) (Eqv Γ) n

def ZilberPinkCongruence : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), IsSignatureTwo Q → ∀ z₀ ∈ cone2 Q, ∀ X, X = connectedComponentIn (cone2 Q) z₀ →
    ∀ Γ, IsCongruenceSubgroup Q X Γ → ZilberPinkHolds2 X (forms2 Q X Γ) (IsSpecialSet Q X Γ) (Eqv Γ) n

end Siegel4.Uniformity2
