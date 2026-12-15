/- Reading edition
Defines the modular j-invariant on the upper half-plane as the cube of E4 divided by the
modular discriminant.
-/

module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.Discriminant

@[expose] public section

open UpperHalfPlane

noncomputable section

namespace ModularForm

def jInvariant (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

end ModularForm
