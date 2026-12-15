/- Reading edition
Combines reduction to identity frames with invariance across nondegenerate identity frame
data to compare stage expression valuations for arbitrary frames.
-/

import P.NumberFields.S.StageFrameInvarianceCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2

theorem stage_invariance_of_identity_reduction (h₁ : StageReductionToIdentityFrame) (h₂ : IdentityFrameInvariance) :
    stageFrameInvariance := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc hZ2 hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc hZ2 hw
  obtain ⟨E', hExtension, e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE hExtension

end ArithmeticCore.NumberFields.CMFieldProperties2
