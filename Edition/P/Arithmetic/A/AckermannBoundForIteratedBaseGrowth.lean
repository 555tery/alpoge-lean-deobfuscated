/- Reading edition
Bounds the effective base function after eight growth jumps followed by fifteen more by
the Ackermann function at level 28.
-/

import P.Vojta.A.AckermannBoundsForEffectiveGrowth

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open ArithmeticCore.V.Vojta

theorem iterated_base_bound_le_ack (b : ℕ) : jump2^[15] (jump2^[8] (importedBaseBound E.importedConstantZero
    importedBlockSize)) b ≤ ack 28 (b + 5) := by
  rw [← Function.iterate_add_apply, Nat.add_comm b]
  exact (iterate_amplify_le_ack_iterate imported_base_le_ack_four_iterate 23 b).trans (iterate_ack_le_ack_succ 27 5 b)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
