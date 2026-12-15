/- Reading edition
Establishes the four-jump input bundle by applying the effective gate from period bounds
within imported height bound results.
-/

import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
import P.Vojta.F.FourfoldGrowthLiftInputAssembly
import P.Arithmetic.C.ComputableHeightBoundsFromPeriodsPart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds

theorem four_jump_inputs_hold : FourJumpInputs := fun G hG hO G' hle =>
  ArithmeticCore.V.Main7.inputs_of_fourfold_lift ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.effective_gate_of_period_bounds G G' ⟨hG, hle⟩ hO

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
