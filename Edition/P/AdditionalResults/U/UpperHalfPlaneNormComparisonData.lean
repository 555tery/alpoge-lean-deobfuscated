/- Reading edition
Defines a centered disk parametrization of the upper half-plane, a weighted function norm,
the comparison center 3i/2, and an explicit error term.
-/

module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.ModularForms.SlashActions

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

def centeredCayley (z : ℍ) (w : ℂ) : ℂ :=
  (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w))

def weightedNorm (k : ℝ) (F : ℍ → ℂ) (ζ : ℍ) : ℝ :=
  ‖F ζ‖ * ζ.im ^ k

def normComparisonCenter : ℍ :=
  ⟨3 / 2 * Complex.I, by simp⟩

def normComparisonError (k T : ℝ) (M n : ℕ) : ℝ :=
  100 * Real.exp 4 * k * T ^ 2 * (2 * Real.log T + 5) / (M * n)

end UpperHalfPlane
