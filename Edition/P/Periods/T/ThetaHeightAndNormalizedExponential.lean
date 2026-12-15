/- Reading edition
Defines level-eight theta constants and their projective height bound, and states
existence of a normalized exponential for an abelian variety under a complex embedding.
-/

import Mathlib.NumberTheory.Height.NumberField
import P.ExplicitBounds.U.UniformizationTransferAndTorsion

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open NumberField Height Matrix Module

variable {g : ℕ}

noncomputable def thetaConstantsLevelEight (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) :
    ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def HasAlgebraicThetaNullOfHeight (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (L : AlgebraicIntermediateField2) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), thetaConstantsLevelEight Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup
namespace Reduction24

theorem exists_uniformization {K : AlgebraicIntermediateField2} (X : AbelianVariety5 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dimension6 X) → _) (u : _ →+ Points4 X σ),
      IsNormalizedUniformization2 (U := U) t u := by
  obtain ⟨c⟩ := uniformization_chart_exists K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end Reduction24

end
