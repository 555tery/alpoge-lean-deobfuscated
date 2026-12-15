/- Reading edition
Combines tangent bounds from Cramer’s rule, nonsingular row selection, chart counting, and
regular box transfer to establish the arithmetic model encoding reduction.
-/

import P.Arithmetic.N.NonsingularCombinedRowSelection
import P.Arithmetic.T.TangentQuotientBoundsFromCramer
import P.Arithmetic.S.SpecializedPolynomialEquationTransfer
import P.Arithmetic.N.NormalizedTangentDataTransfer
import P.Arithmetic.N.NamedBoxRatioTransferPart2
import P.Arithmetic.R.RegularBoxQuotientSizeBoundsPart2
import P.Arithmetic.L.LiftedEquationSystemRegularity
import P.Arithmetic.Q.QuotientSymbolSpecializationTransfer
import P.Arithmetic.R.RegularBoxTransferEstimates
import P.Arithmetic.Q.QuotientSubstitutionByHomogenization
import P.Arithmetic.V.VanishingTransferThroughQuotients
import P.Arithmetic.C.CramerSolutionQuotientEstimates
import P.Arithmetic.B.BoxExpressionRingMapNaturality
import P.Arithmetic.U.UniversalBoxPolynomialEstimates
import P.Arithmetic.B.BoundedAgreementChartCounting
import P.Arithmetic.T.TransferComplexityPowerEstimatesPart2

namespace ArithmeticCore.UniformExplicitBoundsForm
open ImportedModel ExtendedVars.PrimeDefects.TransferCertificate

theorem assemble_arithmetic_model : ColumnExchangeModelReduction := fun bounded =>
  column_exchange_model_construction_reduction lifted_equations_bounded_and_regular
    (point_size_bound_reduction_holds (implicit_derivative_bound_of_cramer bounded cramer_solution_bound)
        quotient_transfer_certificate certificate_map_compatibility certificate_size_bounds admissible_finite_and_card_le)
        exists_nonzero_minor_of_spanning_rows
    admissible_finite_and_card_le (model_transfer_of_quotient_vanishing bounded bounded_vanishing_extension
        equations_and_jacobian_transfer tangent_and_span_transfer chart_class_value_transfer
        certificate_map_compatibility) explicit_bound_gate bounded

end ArithmeticCore.UniformExplicitBoundsForm
