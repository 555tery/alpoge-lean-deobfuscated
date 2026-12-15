/- Reading edition
Proves the final bound is computable by identifying it with g ↦ ack 13 (g+5) and composing
the computable Ackermann function.
-/

import P.Arithmetic.F.FinalBoundPropositions

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Main7

theorem final_bound_computable_holds : FinalBoundComputable := by
  unfold FinalBoundComputable
  have h : weakAckermannBound = fun g => ack 13 (g + 5) := rfl
  rw [h]
  exact computable₂_ack.comp (Computable.const 13)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
