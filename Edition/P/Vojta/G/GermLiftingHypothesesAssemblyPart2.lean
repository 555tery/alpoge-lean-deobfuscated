/- Reading edition
Combines three intermediate implications to derive the germ lifting criterion from eight
hypotheses on the underlying construction.
-/

module
public import P.Vojta.L.LogDerivApproxAndTransferStatements
import P.Vojta.C.ControlledDerivationTestPolynomials
import P.Vojta.A.AbsoluteValueLogCorrectionBoundsPart2
import P.Vojta.L.LargePrimeLogDerivativeCorrectionPart2
import P.Vojta.L.LogDerivativeCorrectionAssembly

namespace ArithmeticCore.V.AtlasAssembly

public theorem assemble_germ_lifting_criterion : GermTransferAssemblyReduction := fun hC hB hR hL hD hI hGood hW =>
  assemble_log_derivative_corrections (construct_controlled_test_family hC hR hL hD hGood) (log_correction_of_valuation_bounds hC hB hR hL hD hI hW)
    (large_prime_log_correction_of_lifts hC hB hR hL hD hW)

end ArithmeticCore.V.AtlasAssembly
