/- Reading edition
Combines the established arithmetic estimates, reduction theorems and auxiliary relation
construction to prove the height elimination factorization statement with the explicit
parameter threshold.
-/

import P.Arithmetic.H.HeightFactorizationReductions
import P.Arithmetic.L.LogHouseClosureProperties
import P.Arithmetic.M.MinkowskiSmallIdealElement
import P.Arithmetic.H.HeightFromNormAndFinitePlaces
import P.Arithmetic.P.PrincipalIdealRadicalComparison
import P.Arithmetic.I.IdealMultiplicityClassDecomposition
import P.Arithmetic.B.BoundedIntegralBezoutRelations
import P.Arithmetic.N.NumberFieldHeightBasicInequalities
import P.Arithmetic.Q.QuadraticMapLogRadicalBound
import P.Arithmetic.C.ComplexQuadraticIterateReturn
import P.Arithmetic.A.AuxiliaryRelationVanishing
import P.Arithmetic.Q.QuadraticMapHeightReduction
import P.Arithmetic.Q.QuadraticIterationDefectReduction
import P.Arithmetic.B.BoundedFractionRepresentation
import P.Arithmetic.S.SplitElementIntoPowerProducts
import P.Arithmetic.P.PowerTwistHouseBound
import P.Arithmetic.B.BoundedRelationDataConstruction
import P.Arithmetic.A.AuxiliaryAssignmentHouseEstimates
import P.Arithmetic.A.AuxiliaryAssignmentNormEstimates

namespace ArithmeticCore.F

theorem factorization_statement2 : ArithmeticCore.HeightElimination.IntegralTupleConstruction auxParamThreshold :=
  factorization_of_arithmetic_inputs log_house_properties2 minkowski_small_ideal_element height_norm_formula
      explicit_polynomial_value_bound power_factorization_log_bound exists_bounded_integral_representative hA8
      quad_map_radical_bound iterate_return_bound relation_assignment_vanishes quad_height_reduction
      large_defect_reduction
    bounded_fraction_representation split_of_power_decomposition power_twist_bound relation_data_existence_of_inputs
        assignment_house_bounds_of_closure assignment_norm_bounds_of_closure

end ArithmeticCore.F
