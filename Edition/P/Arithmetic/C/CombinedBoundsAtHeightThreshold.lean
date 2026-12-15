/- Reading edition
Shows that the combined arithmetic height bounds hold at the chosen height threshold by
applying an explicit-bounds variant to a closed base-scale estimate.
-/

import P.AdditionalResults.P.PairedModuleImportsPart4
import P.Arithmetic.E.EffectiveHeightBoundAssembly

namespace ArithmeticCore.HeightBounds12

theorem combined_bounds_at_height_threshold : ArithmeticCore.V.Main7.CombinedArithmeticBounds ArithmeticCore.V.Main7.heightThreshold5 :=
  ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.height_bounds_of_effective_gate ArithmeticCore.EffectiveDiophantineBounds2.Closed2.model_relation_of_prime_selection

end ArithmeticCore.HeightBounds12
