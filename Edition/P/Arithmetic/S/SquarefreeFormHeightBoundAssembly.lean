/- Reading edition
Combines the main height argument with integer vanishing, number field reduction, and
auxiliary polynomial hypotheses to obtain the squarefree form height bound with error
1/(t+1).
-/

import P.Arithmetic.S.SquarefreeHeightRecursionParameters
import P.Arithmetic.S.SquarefreeFormFactorizationEstimate
import P.Arithmetic.N.NullMembershipFromVerifiedComponents
import P.Arithmetic.W.WittVectorBinaryFormSplitting
import P.Arithmetic.M.MainHeightFromNormalizedWeights
import P.Arithmetic.I.InitialStageWeightEstimates
import P.Arithmetic.P.PositiveStageWeightEstimates
import P.Arithmetic.E.ExplicitInstanceSizeEstimates
import P.Arithmetic.R.RelationPolynomialDegreeBound
import P.Arithmetic.R.RelationCoefficientHouseBounds
import P.Arithmetic.W.WittRelationEvaluationIdentity
import P.Arithmetic.W.WittFamilyConstructionFromSplitting
import P.Arithmetic.W.WittFrobeniusNumeratorNonvanishing

namespace ArithmeticCore.Gadget

theorem exists_pow_eval_lower_bound : HeightBoundReduction :=
  main_height_from_auxiliary_bounds initial_stage_weight_bound positive_stage_weight_bound instance_size_bounds algebraic_dependence_degree relation_coeff_log_house_bound witt_relation_evaluation_identity witt_family_from_splitting frobenius_numerator_nonvanishing

theorem squarefree_height_bound_of_vanishing {B importedBlockSize estimates_of_tangent_lift kf : ℕ → ℕ} {s q : ℕ} (hB : uniformIntegerVanishing B) (hO : numberFieldVanishingReduction importedBlockSize)
    (hc : auxiliaryPolynomialFamilyExists q s estimates_of_tangent_lift kf) (hq : 3 ≤ q) (d t : ℕ) :
    squarefreeFormHeightBound d q (1 / (t + 1)) (squarefreeHeightConstant factorizationConstant B importedBlockSize s estimates_of_tangent_lift kf d q t) :=
  squarefree_height_bound_of_components exists_pow_eval_lower_bound factorization_statement2 MonicPolynomialData.null_membership_statement witt_form_splitting instance_size_bounds hB hO hc hq d t

end ArithmeticCore.Gadget
