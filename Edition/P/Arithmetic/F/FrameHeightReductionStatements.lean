/- Reading edition
Defines the reciprocal root transformation, bounds for roots and evaluation arguments, and
reductions from split polynomial estimates to frame coefficient and argument bounds.
-/

module
public import P.Arithmetic.C.CenteredHeightAndPlaceSumStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
open Polynomial NumberField Height Module ArithmeticCore.ReciprocalDifferenceHeights.Frame

def reverseTranslateRootProduct : Prop := ∀ (K : Type) [Field K] {M : ℕ} (e : Fin M → K) (t : K), (∀ j, e j ≠ t) →
  normalizedReverseTranslate (∏ j, (X - C (e j))) t = ∏ j, (X - C (1 / (e j - t)))

def splitRootAndArgumentBounds : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin M → L),
  Function.Injective e → (∀ j, e j ≠ 0) → (∀ j, e j ≠ 1) → ∀ η : ℝ,
    centeredPolynomialHeight (∏ j, (X - C (e j))) ≤ η → mordell_two_step_corollary (∏ j, (X - C (e j))) 0 ≤ η →
      mordell_two_step_corollary (∏ j, (X - C (e j))) 1 ≤ η →
        (∀ j, logHeight₁ (e j) ≤ A * (finrank ℚ L + η)) ∧
          ∀ t : L, (∀ j, e j ≠ t) → logHeight₁ t ≤ A * (finrank ℚ L + η + mordell_two_step_corollary (∏ j, (X - C (e j))) t)

def splitBoundsFromRatioAndTranslation : Prop := RootDifferenceRatioHeightBound → reverseTranslateRootProduct → splitRootAndArgumentBounds

def SplitPolynomialCoeffHeightBound : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2

def separableSplittingFieldFactorization : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))

def frameBoundsFromSplitEstimates : Prop :=
  splitRootAndArgumentBounds → SplitPolynomialCoeffHeightBound → LogHeightExtension →
      centeredAndTranslatedHeightExtension → separableSplittingFieldFactorization → FrameCoefficientAndArgumentBounds

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
