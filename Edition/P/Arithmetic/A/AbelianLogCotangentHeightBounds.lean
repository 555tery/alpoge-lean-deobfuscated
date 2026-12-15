/- Reading edition
Combines subgroup structure, local derivative cancellation and logarithmic cotangent
estimates to derive height bounds for reduced divisors and codimension two loci in the
abelian setting.
-/

import P.AdditionalResults.A.AbelianCosetEstimateAssembly
import P.Consequences.C.ClosedSubgroupStructure
import P.Consequences.D.DerivationExtensionAndCompatibleSteps
import P.Consequences.G.GenericPointDerivationFrameExistence
import P.Consequences.I.IteratedGrowthLinearBound
import P.Consequences.A.AssembleLocalDerivativeEstimate
import P.Consequences.I.IteratedLogDerivativeHeightEstimate
import P.Consequences.S.SmallnessOfChartSumsInCodimensionTwo
import P.Consequences.L.LocalReducedDivisorEstimate
import P.Consequences.D.DerivationStableIdealsAndRadicals
import P.Consequences.R.ReducedDivisorHeightTransfer
import P.Consequences.C.CodimensionTwoHeightTransfer
import P.Consequences.G.GenericTorusAndIdentityEquations
import P.AdditionalResults.C.ClosedLociAndPointwiseInclusion
import P.AdditionalResults.G.GenericPointsAndReducedDivisorBounds
import P.AdditionalResults.C.CodimensionTwoHeightTransfer

namespace ArithmeticCore.Effective.LogCotangent2

open ArithmeticResults.LogCotangent2

theorem subgroup_structure_and_steps : GenericFrameExistence :=
    derive_generic_frame_existence closed_subgroup_structure uses_steps_of_subgroup_condition

theorem localDerivativeEstimate_holds : LocalLogJacobianSumRepresentation := derive_local_derivative_estimate uniform_linear_bound

theorem reduced_divisor_height_bound : ReducedDivisorHeightBound :=
  reduced_divisor_height_transfer subgroup_structure_and_steps (derive_height_bound_of_local_estimate localDerivativeEstimate_holds)
    (local_reduced_divisor_reduction localDerivativeEstimate_holds (derive_codimension_two_smallness
        localDerivativeEstimate_holds)) offCosetsWithIff

theorem codimension_two_height_bound : CodimensionTwoHeightBound :=
  codimension_two_height_transfer subgroup_structure_and_steps (derive_height_bound_of_local_estimate
      localDerivativeEstimate_holds) (derive_codimension_two_smallness localDerivativeEstimate_holds) offCosetsWithIff

theorem subgroup_structure_consequence : DerivativeWitnessOfEmptyBoundary :=
    valuation_witness_of_deriv_stability subgroup_structure_and_steps

end ArithmeticCore.Effective.LogCotangent2

namespace AbelianSetting2

open ArithmeticResults.LogCotangent2

theorem reduced_divisor_height_bound : AbelianSetting2.ReducedDivisorHeightBound :=
  AbelianSetting2.reduced_divisor_height_transfer projective_group_model_exists (projModel_group_law_holds
      chart_cotangent_relations_holds bracket_relation_holds global_subtraction_law_holds)
      closed_locus_and_inclusion_properties
    ArithmeticCore.Effective.LogCotangent2.subgroup_structure_consequence ArithmeticCore.Effective.LogCotangent2.reduced_divisor_height_bound

theorem codimension_two_height_bound : AbelianSetting2.CodimensionTwoHeightBound :=
  AbelianSetting2.codimension_two_height_transfer projective_group_model_exists closed_sets_have_homogeneous_cuts
      (projModel_group_law_holds chart_cotangent_relations_holds bracket_relation_holds global_subtraction_law_holds)
      closed_locus_and_inclusion_properties
    ArithmeticCore.Effective.LogCotangent2.subgroup_structure_consequence ArithmeticCore.Effective.LogCotangent2.codimension_two_height_bound

end AbelianSetting2
