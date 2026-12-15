/- Reading edition
Formulates uniform bounds for projective preperiodic point counts and polynomial hulls,
together with a small-point containment and density statement for maps of bounded
coefficient height.
-/

import P.AdditionalResults.P.ProjectiveDynamicsAndDensityConjectures

set_option autoImplicit false
noncomputable section
namespace Coordinates4
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}
def degreeClosure3 (C : ℕ) (P : Set (Fin (N + 1) → k)) : Set (Fin (N + 1) → k) :=
  {x | x ≠ 0 ∧ ∀ A : MvPolynomial (Fin (N + 1)) k, A.totalDegree ≤ C → (∀ y ∈ P, eval y A = 0) → eval x A = 0}
def IsClosedCone (D : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := degreeClosure3 D Y = Y ∧ ∀ y ∈ Y, ∀ c : k, c ≠ 0 → c • y ∈ Y
def CoveredByScalarLines (n : ℕ) (P : Set (Fin (N + 1) → k)) : Prop := ∃ x : Fin n → Fin (N + 1) → k, ∀ y ∈ P, ∃ i, ∃ c : k, y = c • x i
def ProjectiveEndomorphism.Bounded2 (f : ProjectiveEndomorphism k N d) (D C : ℕ) : Prop := ∀ Y, IsClosedCone D Y →
  IsDenseIn (f.preperiodicPoints ∩ Y) (degreeClosure3 C (f.preperiodicPoints ∩ Y)) ∧ ∀ n, CoveredByScalarLines n (f.preperiodicPoints ∩ Y) → CoveredByScalarLines C (f.preperiodicPoints ∩ Y)
def UniformComplexPreperiodicBounds : Prop := ∀ (N d D : ℕ) (f : ProjectiveEndomorphism ℂ N d), 2 ≤ d → ∃ C, f.Bounded2 D C
def UniformArithmeticPointBounds : Prop := ∀ (N d D : ℕ) (H : ℝ), 2 ≤ d → ∃ C : ℕ, ∃ ε > (0 : ℝ), ∀ f : ProjectiveEndomorphism Qbar N d, (∀ i m, absoluteLogHeight2 ![1, (f.F i).coeff m] ≤ H) →
  f.Bounded2 D C ∧ ∀ Y, IsClosedCone D Y → ∀ η ∈ Set.Ioc 0 ε, ∃ Z, IsClosedCone C Z ∧ f.small η ∩ Y ⊆ Z ∧ Z ⊆ Y ∧ IsDenseIn (f.small (C * η)) Z
end Coordinates4
