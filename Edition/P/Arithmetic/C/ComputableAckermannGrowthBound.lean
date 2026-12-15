/- Reading edition
Establishes computability of the explicit growth function using computability of the
Ackermann function evaluated at 4b + 21 and b + 5.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Vojta.C.ComputabilityOfGrowthAmplification

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem computable_explicit_growth : CombinedBoundComputable := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (jump2^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact computable_amplify_growth _ ih
  exact all 10

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
