/- Reading edition
Uses a logarithmically bounded weight supported at one prime to combine a filtration
merging estimate with the local join and meet inequality.
-/

import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart3
import P.NumberFields.I.IntervalClipLocalHeightsCopy

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ZeroVolumeConvolutionBound

theorem abs_neg_prime_indicator_le_log_ratio (ℓ pointPairs : Nat.Primes) :
    |(if pointPairs = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log pointPairs := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))

end ZeroVolumeConvolutionBound

theorem local_b_bound_of_merge_and_join (merge : WeightedGridConvolutionBound) (sup :
    JoinMeetEstimates.LocalHeightJoinMeetBound) : ZeroVolumeConvolutionBound := by
  classical
  intro A y z δ R hδ hRadius hRBound hy hz ℓ n hn
  have hy' := (hy.mono_radius (le_max_left R δ)).floor_radius hδ
  have hz' := (hz.mono_radius (le_max_left R δ)).floor_radius hδ
  have h := merge A hδ (le_max_right R δ) hRadius hRBound (hy.mono_radius (le_max_left R δ))
    (hz.mono_radius (le_max_left R δ)) (fun S => A.B.localHeight ℓ S n) (IntervalClipEstimate.localHeight_bot A ℓ n)
    (fun pointPairs => if pointPairs = ℓ then -1 else 0) (Real.log ℓ)⁻¹
        (ZeroVolumeConvolutionBound.abs_neg_prime_indicator_le_log_ratio ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := IntervalClipEstimate.localHeight_top_of_volume_zero A ℓ hn
  rw [IntervalClipEstimate.b_eq_integral_localHeight A ℓ hRadius.1 hn, IntervalClipEstimate.b_eq_integral_localHeight A ℓ hRBound.1 hn,
    IntervalClipEstimate.b_eq_integral_localHeight A ℓ (hRadius.box hRBound).1 hn,
    hy'.integral_eq_sum hδ (fun S => A.B.localHeight ℓ S n) (IntervalClipEstimate.localHeight_bot A ℓ n) top le_rfl,
    hz'.integral_eq_sum hδ (fun S => A.B.localHeight ℓ S n) (IntervalClipEstimate.localHeight_bot A ℓ n) top le_rfl,
    (hy'.box hδ hz').integral_eq_sum hδ (fun S => A.B.localHeight ℓ S n) (IntervalClipEstimate.localHeight_bot A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
