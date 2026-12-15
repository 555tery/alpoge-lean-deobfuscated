/- Reading edition
Establishes Gaussian moment bounds for finite sums of admissibly weighted supports
associated with jointly nondegenerate coordinates when p ≥ 3.
-/

module

public import P.PrimeCoordinates.S.ScalingInvariantDigitMeasure
import P.PrimeCoordinates.W.WeightedSupportMomentRecursion

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

theorem WeightedSupportSystem.gaussian_moments_and_box (D : WeightedSupportSystem W) (hp : 3 ≤ p) {σ : Type}
    [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, isAdmissibleWeight p (γ α)) :
    HasGaussianMoments (coneSum Finset.univ fun α => D.fibre_interp_indicator_eq_box_add (γ α) (E α)) :=
        D.support_sum_has_gaussian_moments hγ hE hp

end AuxiliaryTheory.PrimeCoordinates
