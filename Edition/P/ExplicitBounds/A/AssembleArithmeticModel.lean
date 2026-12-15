/- Reading edition
Combines all proven component lemmas on heights, vanishing transfer, charts, counting and
growth bounds to establish the main arithmetic model statement.
-/

import P.ExplicitBounds.T.TransferComponentBundle
import P.ExplicitBounds.H.HomogenizedQuotientHeightBound
import P.ExplicitBounds.H.HomogenizedVanishingInheritance
import P.ExplicitBounds.C.CramerRuleBoundedSolutions
import P.ExplicitBounds.C.CramerBoundsForTangentCoordinates
import P.ExplicitBounds.C.ChartValueNaturality
import P.ExplicitBounds.U.UniversalBoxPolynomialBounds
import P.ExplicitBounds.B.BoundedChartCounting
import P.ExplicitBounds.I.IndependentRowsFromJointSpanning
import P.ExplicitBounds.T.TransferOfSpecializedJacobianEquations
import P.ExplicitBounds.T.TransferOfNormalizedTangentIdentities
import P.ExplicitBounds.T.TransferOfNamedBoxRatios
import P.ExplicitBounds.Q.QuotientBoundsForRegularBoxValues
import P.ExplicitBounds.L.LiftedEquationRegularity
import P.ExplicitBounds.T.TransferWithAuxiliaryQuotientSymbols
import P.ExplicitBounds.P.PowerBoundsForTransferComplexity
import P.ExplicitBounds.R.RegularBoxTransferAssembly
import P.ExplicitBounds.B.BoundedIntegerPolynomialClosure

namespace ArithBounds.ProjectiveEstimates.TransferCertificate

theorem projectiveEstimates_holds : ProjectiveEstimates.LevelBounds.encodingReduction :=
  main_of_components ⟨quotient_value_bound, vanishing_inherited, cramer_solution_bound, tangent_bound_of_cramer,
    chart_values_natural, universal_box_polynomial_bounds, bounded_charts_count, exists_nonsingular_row_selection,
        transfer_specialized_equations, transfer_normalized_tangent_data, transfer_box_ratio_conditions,
    regular_box_quotient_bounds, lifted_system_bounded_regular, assemble_quotient_symbol_transfer, transfer_complexity_growth_bound,
        assemble_regular_box_transfer⟩ EffectiveChain.polynomial_bound_properties_hold2

end ArithBounds.ProjectiveEstimates.TransferCertificate
