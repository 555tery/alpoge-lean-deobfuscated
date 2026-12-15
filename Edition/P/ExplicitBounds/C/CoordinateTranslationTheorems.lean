/- Reading edition
Collects the coordinate update, translation family, fiber, prime reduction and mass
estimates and records the resulting normalized fiber transfer theorem.
-/

import P.ExplicitBounds.T.TranslatedIntegralSupportFamilies
import P.ExplicitBounds.F.FiberInvariantsAndInterlacingMass
import P.ExplicitBounds.P.PrimePowerCoordinateUpdateEstimates
import P.ExplicitBounds.F.FiberReductionAtSeparatedPrimes
import P.ExplicitBounds.C.CenteredFiberNormEstimates
import P.ExplicitBounds.L.LocalDistancesBetweenTranslatedFibers
import P.ExplicitBounds.N.NormalizedFiberTransferBounds

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.CoordinateTranslation

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithBounds.TowerApproximation2

def coordinateTranslationResults : Prop :=
  coordinateUpdateEstimates ∧ fiberReductionPrimePartition ∧ translationFamilyExistence ∧ admissiblePairAdapted ∧ fiberArithmeticBounds ∧
    centeredFiberNormInvariant ∧ centeredFiberNormBounds ∧ localFiberDistanceBounds ∧ interlacingMassBounds

theorem coordinate_translation_results : coordinateTranslationResults :=
  ⟨coordinate_update_estimates, fiber_reduction_prime_partition, exists_translationFamily, adapted_of_admissiblePair,
      fiber_arithmetic_bounds,
    centered_fiber_norm_invariant, centered_fiber_norm_bounds, local_fiber_distance_bounds, interlacing_mass_bounds⟩

def fiberTransferStatement : Prop :=
  normalizedFiberTransfer

theorem fiber_transfer : fiberTransferStatement :=
  normalized_fiber_transfer

end ArithBounds.CoordinateTranslation
