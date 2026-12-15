/- Reading edition
Combines the degenerate, case-split, ordering, and three nondegenerate relation estimates
to prove an explicit additive-energy bound for weighted sphere points in ℤ⁴ with constant
built from the slice counting function.
-/

module
public import P.Arithmetic.S.SphereMomentsFromOrthogonalPairs
public import P.Arithmetic.S.SphereAdditiveEnergyReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereAdditiveEnergy
open ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

theorem sphere_energy_bound_of_components (hQ : quadrupleSumMonotoneFacts) (hD : DegenerateEnergyBound) (hC :
    DegenerateOrPrimitiveDominance) (hS : SumLeadEnergyBound)
    (hT : secondDominantCaseBound) (hU : thirdDominantCaseBound) (hP : PlaneSliceCountBound) (hM : SphereSetEnergyBound) (K : ℕ → ℕ)
    (hK : hyperplaneOrthogonalCountBound K) :
    sphereSumsetEnergyBound fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  hM _ (sphere_energy_of_pair_count hQ hD hC hS hT hU _ (hP K hK))

end ArithmeticCore.IntegralPointCounting2.SphereAdditiveEnergy
