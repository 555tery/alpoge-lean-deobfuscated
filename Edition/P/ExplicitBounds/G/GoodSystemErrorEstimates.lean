/- Reading edition
Bounds binary entropy by q(log q⁻¹ + 1) and shows good systems with suitable spacing have
small exceptional count, small error radius and controlled spread at small probabilities.
-/

import P.ExplicitBounds.P.PrimeFrameEstimateParameters

open scoped NNReal
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

private lemma binEntropy_le_mul_log_inv {q : ℝ} (hqLtOne : q < 1) :
    Real.binEntropy q ≤ q * (Real.log q⁻¹ + 1) := by
  have hOneSubPos : 0 < 1 - q := sub_pos.2 hqLtOne
  have h : (1 - q) * Real.log (1 - q)⁻¹ ≤ q :=
    calc (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hOneSubPos)) hOneSubPos.le
      _ = q := by rw [mul_sub, mul_inv_cancel₀ hOneSubPos.ne']; ring
  rw [Real.binEntropy]
  linarith

def GoodSystemErrorBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n)
  (b C : ℕ) (J t : ℝ), PrimeFrameScaleBounds S b J t → LargeScaleConditions n b C S.degreeEstimateConstant J t →
  S.degreeErrorBudget ≤ 5 * J ^ 5 ∧ S.stepApproximationError ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.entropyErrorBound p ≤ S.lam / t ^ 6

theorem good_system_error_bounds : GoodSystemErrorBounds := by
  intro A d n S b C J t hS hL
  have hJ20 : (20 : ℝ) ≤ J := hL.hJLarge
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have ht : (20 : ℝ) ≤ t := by linarith [hL.htLarge.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htOne : (1 : ℝ) ≤ t := by linarith
  have hTPowLe : t ^ 500 ≤ J := by
    have hb := hL.hbLarge
    exact (pow_le_pow_right₀ htOne (by omega)).trans hL.hPowB
  have htSqLe : t ^ 2 ≤ J := (pow_le_pow_right₀ htOne (by norm_num)).trans hTPowLe
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hwPow : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJNonneg]; norm_num
  have hJQuarter : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJNonneg]; norm_num
  have hJNeg78 : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJNonneg, ← Real.rpow_neg hJNonneg]; norm_num
  have hJNegThird : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJNonneg, ← Real.rpow_neg hJNonneg]; norm_num
  have hR : (S.quarterRootScale : ℝ) ≤ w ^ 6 := by
    rw [hS.quarterRootScale, ← hJQuarter]; exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have hAbsSumSq : (S.quarterRootScale : ℝ) ^ 2 ≤ J :=
      calc (S.quarterRootScale : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := by gcongr
        _ ≤ w ^ 24 := by rw [← pow_mul]; exact pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := hwPow
    have hc : S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2 ≤ J ^ 2 :=
      calc S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2 ≤ t ^ 2 * (S.quarterRootScale : ℝ) ^ 2 := by
            gcongr; exact hS.degreeEstimateConstant
        _ ≤ J * J := by gcongr
        _ = J ^ 2 := by ring
    rw [PrimeFrameData.degreeErrorBudget, hS.cutoffAt, hS.η, inv_pow, div_inv_eq_mul]
    calc 4 * (J ^ 3 + S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2) * J ^ 2
        ≤ 4 * (J ^ 3 + J ^ 2) * J ^ 2 := by gcongr
      _ ≤ 5 * J ^ 5 := by linarith [mul_nonneg (pow_nonneg hJNonneg 4) (by linarith : (0 : ℝ) ≤ J - 4)]
  ·
    rw [PrimeFrameData.stepApproximationError, hS.η, hJNeg78, ← hwPow]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.quarterRootScale : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [hJNegThird] at hp
    have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
          _ ≤ t ^ 4 * t ^ 42 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 46 := by ring
          _ ≤ J := (pow_le_pow_right₀ htOne (by norm_num)).trans hTPowLe
          _ = (w ^ 8) ^ 3 := by rw [← hwPow]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have hW8 : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 14) htOne]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have hqPos : 0 < q := by positivity
    have hqHalf : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have hqInvLe : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← hwPow]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans hqHalf⟩ ⟨hqPos.le, hqHalf⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := binEntropy_le_mul_log_inv (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) hqInvLe).trans hL.hLogJLe2
    have hsum : Real.binEntropy p + p * (n * S.width2) ≤ (1 / (4 * t ^ 6)) ^ 2 := by
      rw [hS.width2]
      have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := by gcongr
      have htBound : t + 1 + n * (11 * t) ≤ t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hL.htLarge.2.1 (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left htBound hqPos.le]
    rw [PrimeFrameData.entropyErrorBound]
    calc 4 * (S.lam : ℝ) * √(Real.binEntropy p + p * (n * S.width2))
        ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

end ArithBounds
