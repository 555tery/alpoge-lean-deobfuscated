/- Reading edition
Shows that the imported zero constant is a computable function by assembling computability
facts for its admissible bound data.
-/

import P.Arithmetic.C.ConditionalEffectiveAbcConstruction
import P.Arithmetic.E.EffectiveAbcReductionAssembly
import P.Arithmetic.E.ExplicitComparisonBoundArithmetic

namespace ArithmeticCore.Roth2

theorem computable_imported_constant_zero : Computable E.importedConstantZero :=
  E.AdmissibleBounds.vanishing_threshold_computability.2 E.UniformDimensionBounds.importedComparisonConstantDiagonal
      E.importedAuxiliaryConstant E.UniformDimensionBounds.computable_of_id_and_square
      E.AdmissibleBounds.vanishing_threshold_computability.1

end ArithmeticCore.Roth2
