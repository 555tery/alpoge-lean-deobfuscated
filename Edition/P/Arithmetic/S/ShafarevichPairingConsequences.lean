/- Reading edition
Supplies both estimates and extracts four conclusions. No rational polynomial on ℤ² has
image exactly ℕ. The other results give sparsity for bounded-below polynomials, classify
Cantor pairings up to orientation and rule out integer pairing.
-/

import P.Arithmetic.S.ShafarevichPairingReduction
import P.Arithmetic.S.ShafarevichInputSpecialization

namespace ArithmeticCore.Deduction2.BinaryValues2

theorem binary_range_ne_naturals : BinaryRangeNeNaturals := (binary_values_and_pairings_from_estimates binary_jacobian_determinant_bound auxiliary_arithmetic_input).1

theorem fewValuesProof : sourceFewIfBelow := (binary_values_and_pairings_from_estimates binary_jacobian_determinant_bound auxiliary_arithmetic_input).2.1

theorem importedPairingUniquenessTheorem : PairingUnique2 := (binary_values_and_pairings_from_estimates binary_jacobian_determinant_bound auxiliary_arithmetic_input).2.2.1

theorem importedNoIntPairingTheorem : NoIntPairing2 := (binary_values_and_pairings_from_estimates binary_jacobian_determinant_bound auxiliary_arithmetic_input).2.2.2

end ArithmeticCore.Deduction2.BinaryValues2
