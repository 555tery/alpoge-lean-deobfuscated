/- Reading edition
Defines an Ackermann bound for the number of optimal subvarieties and the degrees of their
homogeneous theta coordinate relations at suitable levels.
-/

import P.AdditionalResults.E.ExplicitOptimalSubvarietyBounds

set_option autoImplicit false
namespace GrowthBounds
open Siegel2

def HasComponentBounds (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (SubFamily g), (∀ γ : SubFamily g, CongruentMod M γ.1 1 → γ ∈ Γ) → ∀ V, Closed2 (forms2 Γ) V → ∀ δ, IsCutOutByThetaEquations Set.univ M δ V →
    {W | Optimal2 (forms2 Γ) Γ V W}.Finite ∧ {W | Optimal2 (forms2 Γ) Γ V W}.ncard ≤ C δ ∧
      ∀ W, Optimal2 (forms2 Γ) Γ V W → HasBoundedThetaRelations Set.univ M (dim (forms2 Γ) W) (C δ) W

def AckermannComponentBoundsForm : Prop := ∀ g M, 0 < M → level2 g ∣ M → HasComponentBounds g M fun δ => ack 8 (δ + M)

end GrowthBounds
