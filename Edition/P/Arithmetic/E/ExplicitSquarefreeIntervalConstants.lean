/- Reading edition
Bounds the threshold and both contributions to the counting constant, then combines
interval, prime square divisibility and reciprocal square estimates.
-/

module
public import P.Arithmetic.L.LongNonsquarefreeRunCounts
public import P.Arithmetic.D.DyadicSquarefreeGapCounting

@[expose] public section

noncomputable section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open DyadicGapTailReduction

namespace DyadicRunCountFromHyps

theorem one_le_gap_count_threshold (c : ℕ → ℕ → ℕ) (k : ℕ) : 1 ≤ gapBaseConstant c k := by
  unfold gapBaseConstant
  omega

theorem ten_le_gap_aux_scale (k : ℕ) : 10 ≤ gapMomentPowerBase k := by
  unfold gapMomentPowerBase
  omega

theorem five_scaled_pow_le_gap_constant (k : ℕ) : 5 * (20 * (60 * k : ℝ)) ^ k ≤ (gapMomentFactor k : ℝ) := by
  have h : (20 * (60 * k : ℝ)) = 1200 * k := by ring
  have hpos : (0 : ℝ) ≤ 2 * (gapMomentPowerBase k : ℝ) ^ k := by positivity
  unfold gapMomentFactor
  push_cast
  rw [h]
  linarith

theorem two_aux_pow_le_gap_constant (k : ℕ) : 2 * (gapMomentPowerBase k : ℝ) ^ k ≤ (gapMomentFactor k : ℝ) := by
  have hpos : (0 : ℝ) ≤ 5 * (1200 * k : ℝ) ^ k := by positivity
  unfold gapMomentFactor
  push_cast
  linarith

end DyadicRunCountFromHyps

open DyadicRunCountFromHyps in
theorem interval_bound_of_prime_sq_estimates : DyadicRunCountFromHyps := by
  intro c hB hBaseCondition hAuxiliaryBound hInv k hk x t hx ht
  have hx1 : 1 ≤ x := (one_le_gap_count_threshold c k).trans hx
  rw [gap_starts_ncard_eq_card]
  have htPos : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have hxNonneg : (0 : ℝ) ≤ x := by positivity
  by_cases hTMul : gapMomentPowerBase k ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          gap_starts_card_le_of_witnesses hBaseCondition hAuxiliaryBound hInv k (gapBaseConstant c k)
              (gapMomentPowerBase k) (hB k hk) x t hx hx1
            hTMul ((ten_le_gap_aux_scale k).trans hTMul)
      _ ≤ _ := by gcongr; exact five_scaled_pow_le_gap_constant k
  · have hc : ((squarefreeGapStarts x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast gap_starts_card_le_twice x t hx1
    have hStrictAtK : (t : ℝ) ^ k ≤ (gapMomentPowerBase k : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ gapMomentPowerBase k)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * (gapMomentPowerBase k : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ htPos]
          nlinarith
      _ ≤ _ := by gcongr; exact two_aux_pow_le_gap_constant k

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
