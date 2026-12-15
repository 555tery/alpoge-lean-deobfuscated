/- Reading edition
Defines a local reduction index, its weight capped at 2g−2, a good reduction criterion
with finite exceptional set, and a discriminant-dependent degree inequality.
-/

import P.SurfaceInequalities.B.BaseChangeDegreeAndLocalErrorBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module NumberField IsDedekindDomain SmoothCurveData

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) (l : HeightOneSpectrum (𝓞 F))

def nodeSupport2 : ℕ∞ := ⨅ (ν : ℕ) (_ : HasBoundedNodalModel C (l.valuation F).valuationSubring ν), (ν : ℕ∞)

def cappedLocalBound : ℕ := (min ((2 * C.genus2 - 2 : ℕ) : ℕ∞) (3 * nodeSupport2 C l)).toNat

def ReductionIndexSupportAndVanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F),
    {l | nodeSupport2 C l ≠ 0}.Finite ∧
  ∀ l, nodeSupport2 C l = 0 ↔ C.HasGoodReduction2 (l.valuation F).valuationSubring

def IsAdmissibleZeta : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurveData F), finrank ℚ F ≤ d → C.genus2 = g → degree3 C 2 - degree3 C 1 ≤
    (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| + (1 + ε) * ∑ᶠ l, cappedLocalBound C l * Real.log (Ideal.absNorm l.asIdeal) + A

end ArithmeticCore.BogomolovMiyaokaYauTheory
