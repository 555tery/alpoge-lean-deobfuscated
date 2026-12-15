/- Reading edition
Combines a weighted radical implication for short curves with model comparison and affine
height bounds to obtain a discriminant lower bound for canonical heights of nontorsion
points.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

@[expose] public section

namespace ArithmeticResults

open Filter Topology

noncomputable def canonicalHeight6 {W : WeierstrassCurve ℚ} (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m

def MinimalCurveCanonicalHeightLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ canonicalHeight6 P

def RadicalToMinimalCurveHeightBound : Prop := PrimitiveWeightedRadicalBound → MinimalCurveCanonicalHeightLowerBound

def VariableChangeAffinePointEquivalence : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    ∃ e : W.toAffine.Point ≃+ (C • W).toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (C • W).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h'

def PrimitiveShortModelComparison : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∃ A B : ℤ, shortDiscriminantFactor A B ≠ 0 ∧ IsFourthSixthPrimitive A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(shortDiscriminantFactor A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ ShortCurvePoint A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (shortWeierstrassCurve A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def ShortModelComparisonFromInputs : Prop := MinimalModelCommonScaleBound → VariableChangeAffinePointEquivalence →
    PrimitiveShortModelComparison

def AffineLogHeightDifferenceBound : Prop :=
  ∀ a b : ℚ, a ≠ 0 → ∃ C : ℝ, ∀ x : ℚ, |Height.logHeight₁ (a * x + b) - Height.logHeight₁ x| ≤ C

def CanonicalHeightBoundTransfer : Prop :=
  CanonicalHeightLowerBound2 → PrimitiveShortModelComparison → CanonicalHeightProperties3 →
      AffineLogHeightDifferenceBound → MinimalCurveCanonicalHeightLowerBound

theorem radical_to_minimal_curve_height_bound (hL : RadicalToCanonicalHeightBound) (hS : ShortModelComparisonFromInputs)
    (hM : MinimalModelCommonScaleBound) (hV : VariableChangeAffinePointEquivalence) (hH : CanonicalHeightProperties3)
    (hA : AffineLogHeightDifferenceBound) (hC : CanonicalHeightBoundTransfer) : RadicalToMinimalCurveHeightBound :=
  fun hApproxOf ↦ hC (hL hApproxOf) (hS hM hV) hH hA

end ArithmeticResults
