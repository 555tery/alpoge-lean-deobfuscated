/- Reading edition
Uses summability of weighted join defects to bound their sum over any finite set excluding
a specified prime.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates
    ArithmeticCore.NumberFields.BoxEstimates

theorem away_bound_of_summable (h : JoinDefectSummable) : JoinDefectAwayBound := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.localJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.localJoinDefect ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold ArithmeticModel2.joinDefectAwayFrom ArithmeticModel2.joinDefect
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
