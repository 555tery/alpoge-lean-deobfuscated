/- Reading edition
Uses the coordinate derivative numerator bound to control decomposition coefficients and
unique dual derivations to obtain a shear with nonzero derivative.
-/

import Mathlib
import P.AdditionalResults.D.DualDerivationsAndEliminationBounds
import P.AdditionalResults.P.ParameterDerivativeCoefficientBounds
import P.AdditionalResults.F.FinitenessBranchAndShearInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M

theorem decomposition_coeffs_in_filtration_one : CyclicIsogenyBounds.M.DecompositionCoeffsInFirstFiltration :=
    CyclicIsogenyBounds.M.coeff_filtration_of_denominator_bound
    CyclicIsogenyBounds.E.coordinate_derivative_numerator_bound

end CyclicIsogenyBounds.M

namespace CyclicIsogenyBounds.X

theorem exists_shear_with_nonzero_derivative : CyclicIsogenyBounds.X.ShearWithNonzeroDerivative :=
    CyclicIsogenyBounds.X.shear_nonzero_derivative_of_dual CyclicIsogenyBounds.E.exists_unique_dual_derivation

end CyclicIsogenyBounds.X
