/- Reading edition
Identifies the bounded lift count with an existing matrix count and applies its volume
estimate to obtain the explicit lower bound for large T.
-/

module
public import P.Consequences.C.CongruenceLiftsAndWeightedNormBoundsPart2
public import P.AdditionalResults.S.SL2LiftCountLowerBound

@[expose] public section

namespace ArithmeticResults

theorem bounded_lift_count_eq_count (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    boundedLiftCount p g T = SL2LiftCounting.boundedLiftCount2 p g T :=
  rfl

theorem bounded_lift_count_lower_bound : BoundedLiftCountLowerBound := by
  intro p _ g T hT hT₀
  rw [bounded_lift_count_eq_count]
  exact SL2LiftCounting.lift_count_lower_bound g hT hT₀

end ArithmeticResults
