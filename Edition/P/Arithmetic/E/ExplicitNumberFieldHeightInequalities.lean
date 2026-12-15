/- Reading edition
Combines the established projective, model, local arithmetic, and tangent reductions to
prove the relative height bounds and extract the explicit number field inequality.
-/

import P.Arithmetic.R.RelativeHeightInequalityAssembly
import P.Arithmetic.P.PrimeSelectionGrowthEstimates
import P.Arithmetic.F.ForwardGrowthForArithmeticEstimates
import P.Arithmetic.G.GrowthStepInequalities
import P.Arithmetic.N.NestedPowerBoundArithmetic
import P.Arithmetic.D.DenominatorProductPeriodReduction
import P.Arithmetic.S.ScaledLevelAndRowEstimateAssembly
import P.Arithmetic.N.NineIterateGrowthEstimatePart2
import P.Arithmetic.L.LaurentFrameHeightHelpers
import P.Arithmetic.L.LocalArithmeticModelChoice
import P.Arithmetic.A.ArithmeticModelEncodingAssembly
import P.Arithmetic.A.ArithmeticModelGateProof
import P.Arithmetic.F.FinalHeightEstimateReduction
import P.Arithmetic.R.RootLogDerivativeReductionAssembly
import P.Arithmetic.C.ConjugateCharacteristicPolynomialFactors
import P.Arithmetic.L.LocalLogFactorBoundProof
import P.Arithmetic.F.FirstOrderTruncationMinors
import P.Arithmetic.P.PlaceRestrictionLocalDegrees
import P.Arithmetic.R.RamificationDiscriminantEstimate
import P.Arithmetic.C.ComplementaryMinHeightBound
import P.Arithmetic.B.BoundedIntegralSymbolConstruction
import P.Arithmetic.T.TangentBasisFromRegularSystem
import P.Arithmetic.P.PowerSeriesHenselLifting
import P.Arithmetic.U.UniversalPolynomialCutStep
import P.Arithmetic.Z.ZeroDimensionalHeightBoundProof
import P.Arithmetic.L.LaurentSpecializationAndTangentRelationsPart2
import P.Arithmetic.B.BoundedTangentSystemExistence
import P.Arithmetic.C.CharacteristicPolynomialHeightComparison
import P.Arithmetic.R.RestrictionBoundMonotonicity
import P.Arithmetic.H.HeightIterationStepProof
import P.Arithmetic.T.TowerHeightBoundProof
import P.Arithmetic.T.TowerExponentEstimates

namespace ArithmeticCore.UniformExplicitBoundsForm

theorem general_statement : (∀ r n, sourceRelativeAt r n (descentHeightConstant r n) (descentLevelConstant r n)) ∧
    ExplicitRelativeHeightInequality :=
  assemble_relative_height_inequalities
    ⟨factor_exponent_growth_estimate, assemble_polynomial_growth_bound, growth_step_norm_estimate,
        auxiliary_bound_of_polynomial_growth, denominator_product_bound, ScaledLevelEstimates.scaled_level_estimate,
        addition_law_bound_of_growth_lift,
      imported_model_estimates⟩
    ⟨arithmetic_model_choice, assemble_arithmetic_model, tangent_height_auxiliary_reduction, tower_exponent_reduction⟩
    ⟨congruence2, root_series_factorization_reduction, residue_ratio_place_reduction, exists_log_factor_minor,
        place_restriction_formulas, ramification_discriminant_bound, complementary_height_bound,
      ScaledLevelEstimates.assemble_row_estimate, ScaledLevelEstimates.tangentBoundReduction_holds, bounded_integral_symbols⟩
    ⟨tangent_vectors_of_regular_system, power_series_lifting, cut_step_of_universal_polynomial,
        zero_dimensional_height_bound, tangent_relation, tangent_dimension_estimate, charpoly_height_estimate,
        height_witness_bound_mono,
      height_estimate_of_lifting_data, tower_height_bound3, explicit_projective_level_bound⟩

theorem sharpAllDegreesInput : ExplicitRelativeHeightInequality := general_statement.2

end ArithmeticCore.UniformExplicitBoundsForm
