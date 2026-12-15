/- Reading edition
Assembles the proved auxiliary statements into the elimination chain, yielding integral
elimination, base algebraic relations, valuation bounds, generic nonvanishing, filtration
valuation bounds, a height bound and a bounded difference relation.
-/

import Mathlib
import P.AdditionalResults.I.IntegralAuxiliaryPolynomialWithHeights
import P.AdditionalResults.I.IntegralEliminationViaAuxiliaryPolynomial
import P.AdditionalResults.V.ValuationBoundViaLastVariable
import P.AdditionalResults.G.GenericNonvanishingConditions
import P.AdditionalResults.D.DualDerivationsAndEliminationBounds
import P.AdditionalResults.B.BoundedCoordinateDifferenceRelation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.E

theorem integral_elimination2 : CyclicIsogenyBounds.E.IntegralEliminationExists :=
    CyclicIsogenyBounds.E.integral_elimination_of_aux CyclicIsogenyBounds.E.integral_auxiliary_polynomial_holds
theorem algebraic_relation_over_base : CyclicIsogenyBounds.E.AlgebraicRelationOverBase :=
    CyclicIsogenyBounds.E.algebraic_relation_of_elimination integral_elimination2
theorem valuation_upper_bound : CyclicIsogenyBounds.E.ValuationUpperBound :=
    CyclicIsogenyBounds.E.valuation_bound_of_relation algebraic_relation_over_base
theorem generic_nonvanishing : CyclicIsogenyBounds.E.GenericNonvanishing :=
    CyclicIsogenyBounds.E.generic_nonvanishing_of_relation algebraic_relation_over_base
theorem filtration_valuation_bound : CyclicIsogenyBounds.E.FiltrationValuationBound :=
    CyclicIsogenyBounds.E.filtered_valuation_bound_of_aux valuation_upper_bound
theorem height_bound_from_derivations : CyclicIsogenyBounds.E.HeightBoundFromDerivations :=
    CyclicIsogenyBounds.E.elimination_bound_of_dual_kernel integral_elimination2

end CyclicIsogenyBounds.E

namespace CyclicIsogenyBounds.X

theorem bounded_difference_relation : CyclicIsogenyBounds.X.BoundedDifferenceRelation :=
    CyclicIsogenyBounds.X.bounded_difference_of_base_relation CyclicIsogenyBounds.E.algebraic_relation_over_base

end CyclicIsogenyBounds.X
