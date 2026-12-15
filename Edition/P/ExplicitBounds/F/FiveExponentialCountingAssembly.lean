/- Reading edition
Combines discriminant and generator estimates with a parameterized counting bound, then
derives the five-exponential counting result from the full auxiliary assumptions.
-/

import P.ExplicitBounds.P.ParameterizedMinimalElementCounting
import P.ExplicitBounds.F.FieldCountingReductionStatements
import P.ExplicitBounds.F.FieldGenerationCountingHypotheses
import P.Arithmetic.D.DiscriminantAndTorsionCountingBounds
import P.AdditionalResults.U.UniformNumberFieldCountingBounds
import P.ExplicitBounds.R.RamificationCountFromCoreEstimate
import P.ExplicitBounds.M.MultiplicityFromRamificationSupport
import P.ExplicitBounds.N.NearlyLinearCountFromMultiplicity
import P.ExplicitBounds.M.MalleUpperBoundFromRamification
import P.ExplicitBounds.P.PowerClassCountingByRootExtensions
import P.ExplicitBounds.C.ClassGroupTorsionFromPowerClasses
import P.ExplicitBounds.C.CoreFieldCountFromGenerators
import P.ExplicitBounds.D.DiscriminantDividesPower
import P.ExplicitBounds.I.InertiaIndexAssembly
import P.ExplicitBounds.I.InertiaIndexDividesDiscriminant
import P.ExplicitBounds.R.RamifiedPrimeInertiaWitness
import P.ExplicitBounds.K.KummerExtensionRamification
import P.ExplicitBounds.K.KummerRadicalCountBound

section

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
    ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 CountingFieldsBounds2.FieldCountReductions

theorem five_exp_counts_of_parameterized_count (k : CountingPrerequisites) (count :
    FieldCountReductions.BoundedGeneratorCount generatorCountThreshold) :
    FiveLevelFieldAndTorsionBounds := by
  have core := FieldCountReductions.unramified_outside_of_core2 _ FieldCounting.DiscriminantTools.discr_dvd_pow_holds
      (FieldCountReductions.core_count_from_generators FieldCountReductions.generatorHeightExponent _ k.discriminant k.generated count)
  have h : FieldsUnramifiedOutsideBound fiveLevelFieldCountConstant := fun d g m hm =>
    UniformCountConsequences.at_most_mono (core d g m hm) subset_rfl
        (CountingFieldsBounds2.scaled_rpow_le (five_exponential_comparisons.1 d g) (Nat.cast_nonneg m) _)
  exact ⟨h, FieldCountReductions.multiplicity_of_unramified_outside _ h, FieldCountReductions.nearly_linear_of_multiplicity _
      (FieldCountReductions.multiplicity_of_unramified_outside _ h),
    FieldCountReductions.malle_upper_of_unramified_outside _ (FieldCounting.DiscriminantTools.index_power_divisibility_of_inertia
        FieldCounting.DiscriminantTools.ramified_has_inertia_holds FieldCounting.DiscriminantTools.inertia_index_power_dvd_discriminant) h,
            fun d l g hl K _ _ hK =>
      (FieldCountReductions.class_group_torsion_of_power_classes _ (FieldCountReductions.power_classes_of_unramified_outside _
          FieldCounting.DiscriminantTools.kummer_discr_primes_holds FieldCounting.DiscriminantTools.kummer_count_bound_holds h) d
              l g hl K hK).trans
        (CountingFieldsBounds2.scaled_rpow_le (five_exponential_comparisons.2 d l g) (abs_nonneg _) _)⟩

theorem five_exp_counts_of_ingredients (k : CountingPrerequisites) (s : AuxiliaryEstimates3) (hProjectiveInput2 :
    ProjectiveEstimates.LevelBounds.LevelBoundsAllLevels) :
    FiveLevelFieldAndTorsionBounds :=
  have deriveControlledColorPairs := s.deriveControlledColorPairs k.polynomialBoundLaws k.short
      (s.frames s.cut (s.step s.regularFrameConstruction (s.auxiliary_structure_of_components k.rationalPlaceEquivalence)
          k.mono s.height hProjectiveInput2))
  have linear := s.linear k.polynomialBoundLaws (s.speed k.polynomialBoundLaws k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.deriveRootProductBound k.polynomialBoundLaws (k.roots.roots k.polynomialBoundLaws)))
  five_exp_counts_of_parameterized_count k (parameterized_minimal_count_reduction k.minimalPolynomialCoeffBound linear
    (s.deriveMinimalPolynomialRigidity k.roots.pairModel_property k.roots.coefficientVariation k.roots.split
    (s.integral k.finitePlaceDiscriminantBounds k.radical k.roots.pairModel_property k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.polynomialBoundLaws deriveControlledColorPairs s.rigid_cluster_coloring)))

end ArithBounds.CountingFieldsBounds2.TowerConstants2
