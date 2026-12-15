/- Reading edition
Supplies the additional window weight implication by applying an existing estimate
independently of the three supplied families of laws.
-/

import P.Arithmetic.T.TransvectionFiberLawDependencies
import P.Arithmetic.P.PrimePowerCoordinateCombinationBounds

namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.PrimePowerCombinationApproximation
open ArithmeticCore.E.WindowWeightTheory

theorem additional_window_estimate_of_laws : CoordinateCombinationFromLaws := fun _ _ _ =>
    isWindowWeight.CoordinateCombination.coordinate_combination_bounds

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.PrimePowerCombinationApproximation
