/- Reading edition
Combines rule system exposure, number field reduction, factorization, algebraic estimates
and a power evaluation lower bound to establish the uniform statement.
-/

import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure
import P.Arithmetic.E.ExistenceOfRuleSystemGradeExposure
import P.Arithmetic.I.IntegerVanishingReductionCompletion
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly
import P.Arithmetic.E.ExplicitHeightEliminationFactorization
import P.Arithmetic.H.HeightConductorBoundAssembly
import P.Arithmetic.H.HeightEliminationNullMembership

namespace ArithmeticCore

theorem importedStrengthenedLargeImageExplicitBound : StatementData.Uniform3 :=
  uniform_of_explicit_tower_bounds hRule ConstantTuple2.integer_vanishing_reduction number_field_vanishing_reduction
      F.factorization_statement2 A.null_membership_statement HeightElimination.exists_pow_eval_lower_bound

end ArithmeticCore
