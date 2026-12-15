/- Reading edition
Combines the established auxiliary factorization, shear, relation and interpolation
results to discharge the null membership statement used in height elimination.
-/

import P.Arithmetic.N.NullMembershipFromInterpolationSteps
import P.Arithmetic.F.FactoredQuotientMembershipCriteria
import P.Arithmetic.R.RequiredDegreeLowerBounds
import P.Arithmetic.F.FrobeniusLiftsOfAuxiliaryRelations
import P.Arithmetic.W.WittCopyEmbeddingCompatibility
import P.Arithmetic.A.AuxiliaryWittPairFactorization
import P.Arithmetic.W.WittShearInversionAndWeightBounds
import P.Arithmetic.S.ShearedQuotientSupportBounds
import P.Arithmetic.S.ShearedSupportToRelationMembership
import P.Arithmetic.C.CombiningAuxiliaryIndicatorBounds
import P.Arithmetic.F.FrobeniusUnitFactorCancellation
import P.Arithmetic.F.FirstStageAuxiliaryProductMembership
import P.Arithmetic.B.BoundedMonomialDecomposition
import P.Arithmetic.I.InterpolatedProductStepDecomposition
import P.Arithmetic.I.InterpolatedProductWeightEstimates
import P.Arithmetic.I.IteratedNullSubmoduleMembership
import P.Arithmetic.F.FinalInterpolatedMonomialFormula

namespace ArithmeticCore.A

theorem null_membership_statement : ArithmeticCore.HeightElimination.nullMembershipStatement :=
  null_membership_of_interpolation required_degree_bounds residue_closure_relation_bound copy_embedding_properties
      auxiliary_evaluation_factorization
    (factored_quotient_of_components residue_closure_relation_bound witt_shear_properties sheared_quotient_support
        membership_of_sheared_support auxiliary_evaluation_factorization combined_indicator_weight_bounds
      unit_factor_cancellation)
    first_stage_membership2 exists_auxiliary_polynomials interpolated_product_step_membership
        interpolated_product_weight_bounds iterated_null_membership final_interpolated_product_formula

end ArithmeticCore.A
