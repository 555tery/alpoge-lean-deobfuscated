/- Reading edition
Defines recurrence of points and tangent images under iteration and formulates density
criteria involving periodic images of varieties, invertible derivatives and invariant
correspondences.
-/

import P.AdditionalResults.P.ProjectiveDynamicsAndDensityConjectures

set_option autoImplicit false
noncomputable section
namespace Coordinates4
open MvPolynomial
variable {N d : ℕ}

def ProjectiveEndomorphism.FrameReduction (f : ProjectiveEndomorphism ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop := ∃ a b : ℕ, a < b ∧ f.map_mem2^[b] '' Y = f.map_mem2^[a] '' Y
def tangent2 (Y : Set (Fin (N + 1) → ℂ)) (x : Fin (N + 1) → ℂ) : Set (Fin (N + 1) → ℂ) :=
  {v | ∀ P : MvPolynomial (Fin (N + 1)) ℂ, (∀ y ∈ Y, eval y P = 0) → ∑ i, eval x (pderiv i P) * v i = 0}
def ProjectiveEndomorphism.tangentPreperiodicPoints (f : ProjectiveEndomorphism ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Set (Fin (N + 1) → ℂ) :=
  {x | ∃ a b : ℕ, a < b ∧ (∃ c : ℂ, f.map_mem2^[b] x = c • f.map_mem2^[a] x) ∧ Function.Bijective (fderiv ℂ f.map_mem2^[b] x) ∧
    fderiv ℂ f.map_mem2^[b] x '' tangent2 Y x = fderiv ℂ f.map_mem2^[a] x '' tangent2 Y x}
def TangentPreperiodicDensityCriterion : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphism ℂ N d), 2 ≤ d → ∀ Y, IsConeVariety Y →
  (IsDenseIn (f.tangentPreperiodicPoints Y) Y ↔ f.FrameReduction Y ∧ ∀ n, ∃ x ∈ Y, Function.Bijective (fderiv ℂ f.map_mem2^[n] x))
def ProjectiveEndomorphism.IsAbelianCovered (f : ProjectiveEndomorphism ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : ProjectiveEndomorphism ℂ M (d ^ j)) (B : Set (Fin (M + 1) → ℂ)) (H : AbelianUniformization θ B) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ BiProjectiveVariety Γ ∧ (∀ p ∈ Γ, Sum.elim (f.map_mem2^[j] (p ∘ Sum.inl)) (θ.map_mem2 (p ∘ Sum.inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧
    dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧ f.map_mem2^[n] '' Y ⊆ (· ∘ Sum.inl) '' Γ ∧ ∀ m > 0, ∀ c : ℂ, H.φ ^ m ≠ c • 1
def DynamicalConjecture : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphism ℂ N d), 2 ≤ d → ∀ Y, IsConeVariety Y → IsDenseIn f.preperiodicPoints Y → f.FrameReduction Y ∨ f.IsAbelianCovered Y

end Coordinates4
