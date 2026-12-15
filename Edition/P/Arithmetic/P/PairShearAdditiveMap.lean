/- Reading edition
Packages the pair shear of coordinate families as an additive endomorphism, proves it
surjective using the shear by the negated vector, and bounds every digit depth below n.
-/

import P.Arithmetic.S.SignedDigitScaleLatticeEncoding
import P.CoordinateModels.P.PairedShearsAndLogarithmicBudgets

open scoped NNReal
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def shearAddHom2 {A : Type} [CommRing A] (y : ι → A) : (IsPlaneNorm dep → A) →+ (IsPlaneNorm dep → A) where
  toFun := survives dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [survives]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [survives, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem shear_add_hom_surjective {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (shearAddHom2 (dep := dep) y) := fun v =>
  ⟨survives dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [shearAddHom2, survives]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem level_lt_of_pos (hd : ∀ l, dep l ≤ n) (β : SignedDigitExpansion dep) : SignedDigitExpansion.depth3 β < n :=
    lt_of_lt_of_le β.2 (hd _)

end Weights

end ArithmeticCore.G
