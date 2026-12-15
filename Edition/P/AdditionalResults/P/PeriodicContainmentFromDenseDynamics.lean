/- Reading edition
Formulates eventual containment in a proper periodic variety for varieties with dense
preperiodic points under restrictions on invariant correspondences and multiplicities of
polynomial pullbacks.
-/

import P.AdditionalResults.P.ProjectiveDynamicsAndDensityConjectures

set_option autoImplicit false
namespace Coordinates4
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}

def ProjectiveEndomorphism.HasNoSplitting (f : ProjectiveEndomorphism k N d) : Prop := ∀ (j M : ℕ) (θ : ProjectiveEndomorphism k M (d ^ j)) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)), 1 ≤ j → BiProjectiveVariety Γ →
  (∀ p ∈ Γ, Sum.elim (f.map_mem2^[j] (p ∘ Sum.inl)) (θ.map_mem2 (p ∘ Sum.inr)) ∈ Γ) → (· ∘ Sum.inl) '' Γ = {x | x ≠ 0} → dim Γ = N + 2 →
    dim ((· ∘ Sum.inr) '' Γ) = 1 ∨ dim ((· ∘ Sum.inr) '' Γ) = N + 1
def ProjectiveEndomorphism.HasUnequalPullbackMultiplicities (f : ProjectiveEndomorphism k N d) : Prop := ∀ h : MvPolynomial (Fin (N + 1)) k, h ≠ 0 → ∃ (n e : ℕ) (Q P P' : MvPolynomial (Fin (N + 1)) k),
  Q.IsHomogeneous e ∧ Irreducible Q ∧ Irreducible P ∧ Irreducible P' ∧ ¬ P ∣ h ∧ ¬ P' ∣ h ∧ P' ∣ (bind₁ f.F)^[n] Q ∧
    multiplicity P' ((bind₁ f.F)^[n] Q) < multiplicity P ((bind₁ f.F)^[n] Q)
def ProjectiveEndomorphism.EventuallyInProperPeriodicVariety (f : ProjectiveEndomorphism k N d) (Y : Set (Fin (N + 1) → k)) : Prop :=
  ∃ (a b : ℕ) (X : Set (Fin (N + 1) → k)), 1 ≤ b ∧ IsConeVariety X ∧ dim X ≤ N ∧ f.map_mem2^[b] '' X = X ∧ f.map_mem2^[a] '' Y ⊆ X

def PeriodicContainmentCriterion : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphism ℂ N d), 2 ≤ d → f.HasNoSplitting → f.HasUnequalPullbackMultiplicities → ∀ Y, IsConeVariety Y → dim Y ≤ N → IsDenseIn f.preperiodicPoints Y → f.EventuallyInProperPeriodicVariety Y

end Coordinates4
