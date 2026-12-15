/- Reading edition
Defines explicit constants and a reduction from a bound on exceptional place norms to a
first-coordinate height bound under a reciprocal difference height inequality.
-/

module
public import P.Arithmetic.E.ExplicitSuperellipticCountingBounds
public import P.Arithmetic.R.ReciprocalHeightBoundStatements

@[expose] public section

namespace ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2

def badPlaceHeightFactor (k : ℕ) : ℕ := 2 * (k + 2) ^ 2 * (6 * k + 7) + 2 * (k + 2) * (3 * k + 5)

def scaledRootPairCount (N k : ℕ) : ℕ := N * (k + 2).choose 2

def reciprocalHeightPrecision (N k : ℕ) : ℕ := 3 * (3 * k + 4) * scaledRootPairCount N k

def auxiliaryPointCount (N k K : ℕ) : ℕ := 3 * scaledRootPairCount N k * (badPlaceHeightFactor k + K * (3 * k + 4))

def firstPointHeightBound (N k e K C : ℕ) : ℕ :=
  3 * scaledRootPairCount N k * (badPlaceHeightFactor k * e + 2 * (auxiliaryPointCount N k K + 1) * e + K * ((3 * k + 4) * e + e) + C) + e

noncomputable section

open NumberField Height IsDedekindDomain Real Module ArithmeticCore.ReciprocalDifferenceHeights

def BasePointBadPlaceBound : Prop :=
  ∀ (k : ℕ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), IsNormalizedRootConfiguration ρ →
    rootDifferenceProduct4 ρ x ≠ 0 → rootDifferenceProduct4 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      placeLogNormSum (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀) ≤ badPlaceHeightFactor k *
          (reciprocalDifferenceHeight ρ x + finrank ℚ L)

def FirstPointHeightFromReciprocalBound : Prop :=
  ∀ N k e K C : ℕ, Hyperbolic2 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e →
    ∀ ρ : Fin (k + 1) → L, IsNormalizedRootConfiguration ρ → ∀ (x₀ : L) (x : Fin (auxiliaryPointCount N k K + 1) →
        L), rootDifferenceProduct4 ρ x₀ ≠ 0 →
      (∀ i, rootDifferenceProduct4 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * rootDifferenceProduct4 ρ x₀ = rootDifferenceProduct4 ρ (x i)) ∧
        logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
        log |(discr L : ℝ)| ≤ K * (logHeight₁ (x i) + rootHeightSum2 ρ + e)) →
      ∑ i, reciprocalDifferenceHeight ρ (x i) ≤ placeLogNormSum (badRootPlaces ρ ∪ ⋃ i, pointDifferencePlaces ρ (x i)) +
          1 / ((reciprocalHeightPrecision N k : ℝ) + 1) * (∑ i, logHeight₁ (x i) + rootHeightSum2 ρ) + log |(discr L : ℝ)| + C →
        logHeight₁ (x 0) ≤ firstPointHeightBound N k e K C

def FirstPointBoundFromBadPlaces : Prop := BasePointBadPlaceBound → FirstPointHeightFromReciprocalBound

end

end ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2
