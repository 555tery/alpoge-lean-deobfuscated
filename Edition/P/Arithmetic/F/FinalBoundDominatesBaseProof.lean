/- Reading edition
Shows eight jumps of the imported base bound stay below the final bound, combining an
Ackermann iterate amplification with the bound that iterating ack is dominated by its
successor level.
-/

import P.Arithmetic.F.FinalBoundPropositions

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.E ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem final_bound_dominates_base_holds : FinalBoundDominatesBase := by
  intro b
  have h := (iterate_amplify_le_ack_iterate imported_base_le_ack_four_iterate 8 b).trans (iterate_ack_le_ack_succ 12 5 b)
  rw [weakAckermannBound, Nat.add_comm b 5]
  exact h

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
