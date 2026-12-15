/- Reading edition
States how affine specialisation closure and one height bound transfer to height bounds
with constants evaluated at an explicit polynomial growth of the complexity parameter.
-/

module
public import P.Consequences.U.UniformHeightBoundPredicates
public import P.Consequences.D.DifferentialImagesAndDenseSpecialisations

@[expose] public section

namespace ArithmeticResults.LogCotangent2

def heightBoundTransfer : Prop := SpecialisationsClosedUnderSubAdd → ∀ A B, UniformHeightConductorBound A B →
  UniformPointHeightBound2 (fun g => 3 * A (eliminationGrowthBound g)) fun g d => B (eliminationGrowthBound g) d +
      A (eliminationGrowthBound g) * eliminationGrowthBound g * d

def CoefficientHeightReduction : Prop := ∀ A B, UniformPointHeightBound2 A B →
  UniformDifferenceHeightBound2 (fun g => A (eliminationGrowthBound g) * eliminationGrowthBound g ^ 4)
    fun g d => B (eliminationGrowthBound g) d + A (eliminationGrowthBound g) * eliminationGrowthBound g ^ 5 * d

end ArithmeticResults.LogCotangent2
