import RationalAbc.LocalEstimate.Annihilators

/-!
# Polynomial representatives of linear functionals

The dual weight gives the variable at level j in slot l weight ω l / p ^ j.
For N ≤ p, the map π N represents functionals on polynomials of ordinary
weight below N. Its kernel consists of terms of dual weight at least N.
The last two fields describe the images of the point and weight constraints.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M62496 · lines 14–14
def dualWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

-- Project 11 · P.M62496 · lines 18–23
section
variable (dep) (K : Type) [CommRing K]

def dualWeightAtMost (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | dualWeight p ω a ≤ γ}

def dualWeightBelow (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | dualWeight p ω a < γ}

def dualWeightAtLeast (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | γ ≤ dualWeight p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] [DecidableEq ι]

-- Project 11 · P.M62496 · lines 44–53
variable (p K dep) in
structure Duality [Fintype ι]
    (π : ∀ N : ℝ, WittCoordinatePolynomial K dep →ₗ[K] TruncatedDual p dep K N)
    (e : (ι → ℤ) → WittCoordinatePolynomial K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = dualWeightAtLeast p dep K 1 N
  point_constant : ∀ z, constantCoeff (e z) = 1
  map_point : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((dualWeightAtMost p dep K (indicatorWeight T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      truncatedAnnihilator p dep K N (translatedWeightAbove dep K (integerWittPoint p K z) (indicatorWeight T) θ)
  map_weight : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (dualWeightAtLeast p dep K τ γ).map (π N) = truncatedAnnihilator p dep K N (weightBelow p dep K τ γ)

end RationalAbcReading.LocalEstimate
