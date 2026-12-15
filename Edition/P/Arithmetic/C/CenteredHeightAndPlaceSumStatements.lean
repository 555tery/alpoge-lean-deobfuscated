/- Reading edition
Defines local root separation estimates, their reduction to a global root ratio height
bound, and field extension formulas for projective and centered heights.
-/

module
public import P.Arithmetic.T.ThreePointPolynomialNormalization

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
open Polynomial NumberField Height Module ArithmeticCore.ReciprocalDifferenceHeights.Frame

def centeredHeightPlaceSum : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), weightedCenteredCoefficients g ≠ 0 →
  centeredPolynomialHeight g = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (centeredCoefficientRadius v.1 g) +
    ∑ᶠ w : FinitePlace F, Real.log (centeredCoefficientRadius w.1 g)

def rootDifferenceRadiusBound : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (g : K[X]) (r r' : K),
  g.Monic → 2 ≤ g.natDegree → g.eval r = 0 → g.eval r' = 0 →
    w (r - r') ≤ 4 * centeredCoefficientRadius w g ∧ (IsNonarchimedean w → w (r - r') ≤ centeredCoefficientRadius w g)

def RootDifferenceRatioHeightBound : Prop := ∀ (L : Type) [Field L] [NumberField L] (g : L[X]) (r₁ r₂ r₃ : L), g.Monic →
  2 ≤ g.natDegree → g.eval r₁ = 0 → g.eval r₂ = 0 → g.eval r₃ = 0 → r₃ ≠ r₂ →
    logHeight₁ ((r₁ - r₂) / (r₃ - r₂)) ≤ centeredPolynomialHeight g + finrank ℚ L * Real.log 4

def ratioBoundFromLocalEstimates : Prop := centeredHeightPlaceSum → rootDifferenceRadiusBound → RootDifferenceRatioHeightBound

def infinitePlaceSumExtension : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v

def finitePlaceSumExtension : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))

def LogHeightExtension : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x

def heightExtensionFromPlaceSums : Prop := infinitePlaceSumExtension → finitePlaceSumExtension → LogHeightExtension

def centeredAndTranslatedHeightExtension : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], centeredPolynomialHeight (g.map (algebraMap F L)) = finrank F L * centeredPolynomialHeight g) ∧
    ∀ (f : F[X]) (t : F), mordell_two_step_corollary (f.map (algebraMap F L)) (algebraMap F L t) =
        finrank F L * mordell_two_step_corollary f t

def centeredExtensionFromProjective : Prop := LogHeightExtension → centeredAndTranslatedHeightExtension

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
