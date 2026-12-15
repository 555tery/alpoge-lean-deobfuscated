/- Reading edition
Combines energy case estimates, nonnegativity of constants and moment interpolation to
derive all p ≥ 4 moment bounds for sphere exponential sums from orthogonal pair counts.
-/

module
public import P.Arithmetic.S.SphereEnergyFromOrthogonalPairs
public import P.Arithmetic.S.SphereExponentialSumMoments

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.LevelBounds
open ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

theorem sphere_moment_of_pair_count (hQ : quadrupleSumMonotoneFacts) (hD : DegenerateEnergyBound) (hC :
    DegenerateOrPrimitiveDominance) (hS : SumLeadEnergyBound) (hT : secondDominantCaseBound)
    (hU : thirdDominantCaseBound) (hN : EnergyConstantAtLeastOne) (hL : HigherMomentBound) (C : ℝ → ℝ) (hP : orthogonalPairCountBound C) :
    sphereMomentBound (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  have hE := sphere_energy_of_pair_count hQ hD hC hS hT hU C hP
  exact hL _ (hN _ hE) hE

end ArithmeticCore.IntegralPointCounting2.LevelBounds
