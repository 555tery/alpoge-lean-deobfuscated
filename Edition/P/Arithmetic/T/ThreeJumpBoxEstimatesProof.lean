/- Reading edition
Establishes the three-jump box estimates by applying the imported base-scale box estimate
to a growth function and any function dominating its third jump.
-/

import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
import P.Arithmetic.E.EffectiveVojtaBoundsAssembly

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

theorem three_jump_box_estimates_hold : ThreeJumpBoxEstimates := fun G hG _ G' h =>
    ArithmeticCore.EffectiveDiophantineBounds2.size_holds_of_iterated_lift G G' ⟨hG, h⟩

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
