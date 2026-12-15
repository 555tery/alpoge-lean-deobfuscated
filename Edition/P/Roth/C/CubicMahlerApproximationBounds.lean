/- Reading edition
Defines the complex polynomial associated with four integer coefficients and formulates
Mahler measure dependent lower bounds for rational approximation to its real roots.
-/

module
public import P.Roth.W.WeightedThueStatementsMirrorCopy

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

def binaryCubicComplexPoly (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)

def CubicRootApproximationMahlerBound (β hNonneg7 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → binaryCubic c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (binaryCubicComplexPoly c).mahlerMeasure * max 1 hNonneg7 ≤ y →
      ((binaryCubicComplexPoly c).mahlerMeasure * y) ^ (-cubicApproximationExponent β) / 150 < |α - x / y|

def EffectiveCubicRootApproximationMahler : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ hNonneg7 : ℝ,
    CubicRootApproximationMahlerBound β hNonneg7

def CubicRootApproximationMahlerWithThresholds (hNonneg7 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → CubicRootApproximationMahlerBound (1 / ((n : ℝ) + 1)) (hNonneg7 n)

end ArithmeticCore.Roth2
