/- Reading edition
Proves real inequalities bounding d·log Q by S/2 and an accumulated height expression by
10⁷·N·λ·z times a fifth power of a logarithmic parameter.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.HeightBudget

theorem frame_log_error_le_lift {d c S z Q : ℝ} (hdNonneg : 0 ≤ d) (hd : d ≤ c) (hc : 100 ≤ c) (hCPowTenLeS2 : c ^ 10 ≤ S)
    (hQPos9 : 0 ≤ Real.log Q) (hQ : Real.log Q ≤ 7 * z) (hZLeSqrt : z ≤ Real.sqrt S) :
    d * Real.log Q ≤ S / 2 := by
  have hc0 : 0 ≤ c := by linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) hCPowTenLeS2
  have h1 : Real.sqrt ((c ^ 5) ^ 2) ≤ Real.sqrt S :=
    Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hCPowTenLeS2)
  rw [Real.sqrt_sq (by positivity)] at h1
  have h4 : (10 : ℝ) ^ 8 ≤ c ^ 4 := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  have hFourteenCLeFifth : 14 * c ≤ c ^ 5 := by
    have : c ^ 5 = c * c ^ 4 := by ring
    rw [this]; nlinarith
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have hs0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  have hzSign : 0 ≤ 7 * z := hQPos9.trans hQ
  calc d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQ hQPos9 hc0
    _ ≤ c * (7 * Real.sqrt S) := by gcongr
    _ = (14 * c) * Real.sqrt S / 2 := by ring
    _ ≤ c ^ 5 * Real.sqrt S / 2 := by gcongr
    _ ≤ Real.sqrt S * Real.sqrt S / 2 := by gcongr
    _ = S / 2 := by rw [hsq]

theorem height_bound_or_degenerate {S G logBound3 z lam Y Q N d c : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ logBound3)
    (hLogSLe3 : Real.log S ≤ logBound3) (hLogGLe2 : Real.log G ≤ logBound3) (hLogYLe2 : Real.log Y ≤ logBound3)
        (hY : 1 ≤ Y) (hOneLeZ4 : 1 ≤ z)
    (hZLeSqrt : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (hSPowFortyLeLam : S ^ 40 ≤ lam) (hdNonneg : 0 ≤ d)
    (hd : d ≤ c) (hc1 : 1 ≤ c) (hExpNonneg3 : c ≤ logBound3) :
    N * ((S ^ 30 + 4 * c * lam * (40 * Real.sqrt (2 * d * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * d * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * logBound3 ^ 5 := by
  set σ := Real.sqrt (2 * d * Real.log Q + 2) with hσ
  have hLogQNonneg : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hDLogQNonneg : 0 ≤ d * Real.log Q := mul_nonneg hdNonneg hLogQNonneg
  have hσ2 : σ ^ 2 = 2 * d * Real.log Q + 2 := Real.sq_sqrt (by nlinarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hSigmaPos : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  have hS0 : 0 < S := by linarith
  have hzSign : 0 < z := by linarith
  have hDLogQBound : d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQz hLogQNonneg hc0.le
  have hSigmaSqBound : σ ^ 2 ≤ 16 * c * z := by
    rw [hσ2]
    have : 2 ≤ 2 * c * z := by nlinarith
    nlinarith
  have hLogZLeHalfL : Real.log z ≤ logBound3 / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log hzSign hZLeSqrt
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have hLogCLeL : Real.log c ≤ logBound3 := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have hLogSigmaLeTwiceL : Real.log σ ≤ 2 * logBound3 := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * c * z) := Real.log_le_log (by positivity) hSigmaSqBound
    have h3 : Real.log (16 * c * z) = Real.log 16 + Real.log c + Real.log z := by
      rw [Real.log_mul (by positivity) hzSign.ne', Real.log_mul (by norm_num) hc0.ne']
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have hLogSigmaNonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul hSigmaPos.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with hADef
  have hANonneg : 0 ≤ A := by rw [hADef, hA]; linarith
  have hALeFiveL : A ≤ 5 * logBound3 := by rw [hADef, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have hRhoNonneg : 0 ≤ ρ := by positivity
  have hTwoLeSigmaL : 2 ≤ σ * logBound3 := by
    have := mul_le_mul hσ1 hL2 (by norm_num) hSigmaPos.le
    linarith
  have hRhoLeSigmaLBound : ρ ≤ 202 * σ * logBound3 := by
    have : σ * A ≤ σ * (5 * logBound3) := mul_le_mul_of_nonneg_left hALeFiveL hSigmaPos.le
    rw [hρ]; linarith
  have hRhoSqBound : ρ ^ 2 ≤ 652864 * c * z * logBound3 ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * logBound3) ^ 2 := pow_le_pow_left₀ hRhoNonneg hRhoLeSigmaLBound 2
    have h2 : (202 * σ * logBound3) ^ 2 = 40804 * σ ^ 2 * logBound3 ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * logBound3 ^ 2 ≤ 40804 * (16 * c * z) * logBound3 ^ 2 := by
      have := sq_nonneg logBound3
      gcongr
    linarith
  have hLogTwoYSqBound : Real.log (2 * Y ^ 2) ≤ 3 * logBound3 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast; linarith
  have hLog2Y2Nonneg : 0 ≤ Real.log (2 * Y ^ 2) := Real.log_nonneg (by nlinarith)
  have hLamNonneg : 0 ≤ lam := le_trans (by positivity) hSPowFortyLeLam
  have hcc : c * c ≤ logBound3 ^ 2 := by nlinarith
  have hT : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ 7834368 * (lam * z * logBound3 ^ 5) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * c * z * logBound3 ^ 2) := mul_le_mul_of_nonneg_left hRhoSqBound hLamNonneg
    have h2 : lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ lam * (652864 * c * z * logBound3 ^ 2) * (3 * logBound3) :=
      mul_le_mul h1 hLogTwoYSqBound hLog2Y2Nonneg (by positivity)
    have h3 : 4 * c * (lam * (652864 * c * z * logBound3 ^ 2) * (3 * logBound3)) =
        7834368 * (c * c) * (lam * z * logBound3 ^ 3) := by ring
    have h4 : 7834368 * (c * c) * (lam * z * logBound3 ^ 3) ≤ 7834368 * logBound3 ^ 2 * (lam * z * logBound3 ^ 3) := by
      have : 0 ≤ lam * z * logBound3 ^ 3 := by positivity
      gcongr
    have h5 : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) = 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) := by ring
    have hScaledRhoSqLogBound : 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) ≤
        4 * c * (lam * (652864 * c * z * logBound3 ^ 2) * (3 * logBound3)) := by gcongr
    have h7 : 7834368 * logBound3 ^ 2 * (lam * z * logBound3 ^ 3) = 7834368 * (lam * z * logBound3 ^ 5) := by ring
    linarith
  have hNNonneg : 0 ≤ N := by linarith
  have hSThirtyLeLam : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hSPowFortyLeLam
  have hThirtyTwoLeLFifth : 32 ≤ logBound3 ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 5
    norm_num at this; linarith
  have hThirtyTwoLeZLFifth : 32 ≤ z * logBound3 ^ 5 := by
    have := mul_le_mul hOneLeZ4 hThirtyTwoLeLFifth (by norm_num) hzSign.le
    linarith
  have hEightLamLeProduct : 8 * lam ≤ lam * z * logBound3 ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left hThirtyTwoLeZLFifth hLamNonneg
    have h2 : lam * (z * logBound3 ^ 5) = lam * z * logBound3 ^ 5 := by ring
    linarith
  have hNMulTBound := mul_le_mul_of_nonneg_left hT hNNonneg
  have hNMulSThirtyLeNLam := mul_le_mul_of_nonneg_left hSThirtyLeLam hNNonneg
  have hNMulAuxBound := mul_le_mul_of_nonneg_left hEightLamLeProduct hNNonneg
  have hSThirtyLeNMul : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + 3 * S ^ 30 := by ring
  have hR : 10 ^ 7 * N * lam * z * logBound3 ^ 5 = 10000000 * (N * (lam * z * logBound3 ^ 5)) := by ring
  have hNProductReassoc : N * (7834368 * (lam * z * logBound3 ^ 5)) = 7834368 * (N * (lam * z * logBound3 ^ 5)) := by ring
  have hNEightLamReassoc : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [hNProductReassoc] at hNMulTBound
  rw [hNEightLamReassoc] at hNMulAuxBound
  have hX : 0 ≤ N * (lam * z * logBound3 ^ 5) := by positivity
  linarith

end ZeroEstimates.Field.Quantitative2.HeightBudget
