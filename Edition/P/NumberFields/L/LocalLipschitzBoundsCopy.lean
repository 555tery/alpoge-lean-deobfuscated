/- Reading edition
Duplicate edition proving Lipschitz dependence on the base point of constrained values,
local filtration values, and local heights, bundled into the local Lipschitz statement.
-/

import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart3
import P.NumberFields.L.LocalFiltrationValueOnIndicators

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory MetricCone ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalContinuityBounds

theorem busemann_zero_left (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) : (A.bracket2 q).b 0 n = 0 := by
  have h := (A.bracket2 q).busemann_smul_shift 0 0 (0 : A.M.F) n
  rwa [Filtration2.translate_zero, MetricCone.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem constrained_value_lipschitz (A : LocalExpansionData) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.constrainedValue q n T - A.constrainedValue q n' T| ≤ Real.log q * dist n n' := by
  have hLogBound28 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := Closed2.PureLift.abs_heightAt_sub_le_dist (T := (A.bracket2 q).T) (A.B.pure2 q T).1 n n'
  rw [LocalExpansionData.constrainedValue, LocalExpansionData.constrainedValue, show A.indexWeight T + Real.log q * A.B.localHeight q T
      n - (A.indexWeight T + Real.log q * A.B.localHeight q T n') =
      Real.log q * (A.B.localHeight q T n - A.B.localHeight q T n') by ring, abs_mul, abs_of_nonneg hLogBound28]
  exact mul_le_mul_of_nonneg_left h hLogBound28

theorem local_filtration_value_lipschitz (A : LocalExpansionData) (q : Nat.Primes) (n n' : A.X q) (hn : (A.bracket2 q).volume3 n = 0)
    (hn' : (A.bracket2 q).volume3 n' = 0) (y : A.M.F) :
    |A.localFiltrationValue q n y - A.localFiltrationValue q n' y| ≤ Real.log q * (norm2 y.center2 * dist n n') := by
  have hLogBound28 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.bracket2 q).center_properties y 0).2.2.2.2 n n' hn hn'
  rw [busemann_zero_left, busemann_zero_left, sub_zero, sub_zero, Filtration2.truncation_zero] at h
  rw [LocalExpansionData.localFiltrationValue, LocalExpansionData.localFiltrationValue, show A.D y - Real.log q *
      (A.bracket2 q).b y n - (A.D y - Real.log q * (A.bracket2 q).b y n') =
      -(Real.log q * ((A.bracket2 q).b y n - (A.bracket2 q).b y n')) by
        ring, abs_neg, abs_mul, abs_of_nonneg hLogBound28]
  exact mul_le_mul_of_nonneg_left h hLogBound28

theorem local_height_lipschitz_sub (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) (hn : (A.bracket2 q).volume3 n = 0)
    (S T : A.M.Sub Unit) :
    |A.B.localHeight q S n - A.B.localHeight q T n| ≤ √(ValuedLattice.dist2 S T) * dist n ImportedChain.o := by
  have h := ((A.bracket2 q).center_properties (Filtration2.indicator2 S) (Filtration2.indicator2 T)).2.2.2.2
      n ImportedChain.o hn (A.bracket2 q).height_origin
  rw [(A.bracket2 q).busemann_origin, (A.bracket2 q).busemann_origin, sub_zero, sub_zero,
      LocalValueScaledIndicator.busemann_indicator_eq_local_height3 A q n S hn,
    LocalValueScaledIndicator.busemann_indicator_eq_local_height3 A q n T hn] at h
  have hc : dist (Filtration2.indicator2 S).center2 (Filtration2.indicator2 T).center2 ≤ √(ValuedLattice.dist2 S T) := by
    refine (Filtration2.dist_truncation_le (A.bracket2 q).mass_eq_one _ _).trans_eq ?_
    rw [← Filtration2.dist_indicator_sq, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end LocalContinuityBounds

theorem local_continuity_bounds : LocalContinuityBounds := fun A q n n' hn hn' =>
  ⟨LocalContinuityBounds.constrained_value_lipschitz A q n n', LocalContinuityBounds.local_filtration_value_lipschitz A q n n' hn hn',
      LocalContinuityBounds.local_height_lipschitz_sub A q n hn⟩

end ArithmeticCore.NumberFields.BoxEstimates
