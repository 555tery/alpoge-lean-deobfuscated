/- Reading edition
Derives from the parameter set and special linear containment hypotheses explicit bounds
of the form 5J⁵, 3J^(−7/8) and λ/t⁶ on quantities attached to the Frobenius data.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSelection

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Setup2

theorem scale_error_bounds_of_growth : frobeniusParameterErrorBounds := by
  intro A d n S b C J t hN hB
  have hBSpec := hB.powerBound3
  have hJNonneg : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have hJPos : (0:ℝ) < J := by linarith
  obtain ⟨_, hLinLeT, _⟩ := hB.t_lower_bound
  have hNNonneg : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hTwentyLeT : (20:ℝ) ≤ t := by linarith
  have hOneLeT : (1:ℝ) ≤ t := by linarith
  have hTPos : (0:ℝ) < t := by linarith
  have hTPowLeJ : t ^ 500 ≤ J := by
    have hb := hB.hTwentyLeB
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ hOneLeT (by omega)
      _ ≤ J := hB.hTPowLargeLeJ
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hJPos _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have hwPow : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJNonneg]; norm_num
  have hJQuarterEq : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJNonneg]; norm_num
  have hJNegSevenEighths : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJNonneg, ← Real.rpow_neg hJNonneg]; norm_num
  have hJNegThirdEq : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJNonneg, ← Real.rpow_neg hJNonneg]; norm_num
  have hResidualLe : (S.depth5 : ℝ) ≤ w ^ 6 := by
    rw [hN.depth5, ← hJQuarterEq]; exact Nat.floor_le (Real.rpow_nonneg hJNonneg _)
  have hTSqLeJ : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ hOneLeT (by norm_num)) hTPowLeJ
  have hSizeLeFiveJ : S.levelBounds3 ≤ 5 * J ^ 5 := by
    have hResidualSqLe : (S.depth5 : ℝ) ^ 2 ≤ J := by
      calc (S.depth5 : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hResidualLe 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := hwPow
    have hX : S.c₀ * (S.depth5 : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.depth5 : ℝ) ^ 2 ≤ t ^ 2 * (S.depth5 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul hTSqLeJ hResidualSqLe (by positivity) hJNonneg
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have hJNeZero : J ≠ 0 := hJPos.ne'
    show 4 * (S.Db + S.c₀ * (S.depth5 : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.Db, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have hTranslateLe : S.translateWitt ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [hJNegSevenEighths]
    show Real.sqrt (8 * S.depth5 * S.η) ≤ _
    rw [hN.η, ← hwPow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hWNeZero : w ≠ 0 := hw0.ne'
    calc 8 * (S.depth5 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨hSizeLeFiveJ, hTranslateLe, ?_⟩
  intro p hp0 hp
  rw [hJNegThirdEq] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have hTwentyPowLe : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) hTwentyLeT 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at hTwentyPowLe; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ hOneLeT (by norm_num)
        _ ≤ J := hTPowLeJ
        _ = w ^ 24 := hwPow.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have hWPowPos : 0 < w ^ 8 := by positivity
  have hOneLeTPow : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ hOneLeT
  have hFourLeWPow : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have hQPos : 0 < q := by positivity
  have hQLeHalf : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have hOneSubQPos : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp hQLeHalf⟩ ⟨hQPos.le, hQLeHalf⟩ hp
  have hEntropyLe : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have hqInvLe : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← hwPow]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr hQPos) hqInvLe
        _ ≤ t := hB.hLogLe46
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos hOneSubQPos
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 hOneSubQPos.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ hOneSubQPos.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA hQPos.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.logP2) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.logP2]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    have hTMulLe : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left hLinLeT hTPos.le
    have hSumLeTSq : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left hSumLeTSq hQPos.le
    have hTwoTSqEq : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [hTwoTSqEq]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.logP2)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ hWPowPos (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.logP2)) ≤ S.lam / t ^ 6
  have hLamNonneg : (0:ℝ) ≤ S.lam := S.lam.2
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.logP2))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring

end ArithmeticCore.E.Setup2
