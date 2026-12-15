/- Reading edition
Combines quotient factorisation, substituted equation and bounded kernel lemmas to show
tangent systems either vanish on a small auxiliary polynomial or admit bounded scaled
generators.
-/

import P.Arithmetic.P.PointBoundsFromEmbeddingEstimates
import P.Arithmetic.B.BoundedAdjunctionByMonicLifting
import P.Arithmetic.P.ParameterSubstitutionAndMappedSolutions
import P.Arithmetic.V.VanishingTransferByMonicRemainder
import P.Arithmetic.A.ApproximationAndSubstitutedEquations
import P.Arithmetic.S.SpecializationAndCoefficientBounds
import P.Arithmetic.S.SpecializedRelationHeightBounds
import P.Arithmetic.D.DualNumberEvaluationAndDerivatives
import P.Arithmetic.G.GrowthStepForRegularEmbeddings
import P.Arithmetic.R.RegularSpecializationViaVanishingTransfer

namespace ArithmeticCore.PointBounds2
open ExtendedVars.PointBounds2.PointBoundReduction

theorem kernel_alternative_holds : PointBoundReduction :=
  point_bounds_from_hypotheses monic_relation_vanishing_transfer mapped_solution_transfer relation_bound_of_quotient_height
      (regular_specialization_of_transfer monic_relation_vanishing_transfer) substituted_equations_of_approx
    (coordinate_derivative_of_approx substituted_equations_of_approx) growth_implies_bounded_adjunction
        specialization_bound_of_growth embedding_bound_of_third_iterate

end ArithmeticCore.PointBounds2
