/- Reading edition
Combines quotient substitution, vanishing transfer, Cramer bounds, chart naturality, and
counting estimates to establish the conditional prime defect transfer statement.
-/

import P.Arithmetic.T.TransferCertificateAssembly
import P.Arithmetic.Q.QuotientSubstitutionByHomogenization
import P.Arithmetic.V.VanishingTransferThroughQuotients
import P.Arithmetic.C.CramerSolutionQuotientEstimates
import P.Arithmetic.T.TangentBoundsFromCramer
import P.Arithmetic.B.BoxExpressionRingMapNaturality
import P.Arithmetic.U.UniversalBoxPolynomialEstimates
import P.Arithmetic.B.BoundedAgreementChartCounting
import P.Arithmetic.N.NonsingularSpanningRowSelection
import P.Arithmetic.S.SpecializedEquationTransfer
import P.Arithmetic.N.NormalizedTangentEquationTransfer
import P.Arithmetic.N.NamedBoxRatioTransfer
import P.Arithmetic.R.RegularBoxQuotientBounds
import P.Arithmetic.L.LiftedSystemRegularity
import P.Arithmetic.Q.QuotientSymbolTransfer
import P.Arithmetic.T.TransferComplexityPowerEstimatesPart2
import P.Arithmetic.R.RegularBoxTransferAssembly
import P.Vojta.B.BoundedIntegerPolynomialClosure

namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

theorem encoding_reduction : ArithmeticCore.One.ColumnExchangeModelReduction :=
  encoding_reduction_of_transfers ⟨quotient_transfer_certificate, bounded_vanishing_extension, cramer_solution_bound,
      tangent_bound_from_cramer, certificate_map_compatibility, certificate_size_bounds,
    admissible_finite_and_card_le, nonsingular_row_selection, specialized_equation_transfer, normalized_tangent_transfer,
        box_ratio_transfer, regular_box_quotient_bounds, lifted_system_regular, quotient_symbol_transfer,
        explicit_bound_gate,
    regular_box_transfer⟩ ArithmeticCore.V.Vojta.polynomial_bound_properties2

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
