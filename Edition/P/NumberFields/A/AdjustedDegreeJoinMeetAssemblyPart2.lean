/- Reading edition
Derives nonnegativity of the join defect away from a prime from summability and combines
degree and counting estimates to obtain the adjusted join and meet bound.
-/

import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace AdjustedJoinMeetEstimates

theorem join_defect_away_nonneg_of_summable (A : LocalExpansionData) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.localJoinDefect ℓ S T) : 0 ≤ A.B.joinDefectAwayFrom q S T := by
  have h' : Real.log q * A.B.localJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.localJoinDefect ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold ArithmeticModel2.joinDefectAwayFrom ArithmeticModel2.joinDefect
  linarith

end AdjustedJoinMeetEstimates

theorem adjusted_join_meet_bound_of_parts (deg : JoinMeetEstimates.IndexWeightJoinMeetBound) (summable : JoinMeetEstimates.WeightedJoinDefectSummability)
    (hBoundInput5 : JoinMeetEstimates.LocalHeightJoinMeetBound) : ConstrainedValueJoinDefectBound := by
  intro A q n S T hS hT
  refine ⟨AdjustedJoinMeetEstimates.join_defect_away_nonneg_of_summable A q (summable A S T hS hT), ?_⟩
  have hDegreeBound := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (hBoundInput5 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold LocalExpansionData.constrainedValue ArithmeticModel2.joinDefectAwayFrom
  linarith [hb, hDegreeBound]

end ArithmeticCore.NumberFields.BoxEstimates
