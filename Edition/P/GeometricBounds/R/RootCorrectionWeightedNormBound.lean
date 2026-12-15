/- Reading edition
Combines bounds on the input series, coefficients, exponents, and number of terms to
control every truncated weighted norm of a fixed point by δ.
-/

import P.GeometricBounds.T.TruncatedWeightedPowerSeriesNorm

noncomputable section

open PowerSeries Finset

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.RootCorrectionBounds
open ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.WeightedNorm

variable {R : Type} [CommRing R]

theorem root_correction_weighted_norm_le {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {a b K : ℕ} {t : R} {Y P : PowerSeries R}
    {ι : Type} {L : Finset ι} {c : ι → R} {e f g : ι → ℕ} {r x δ A : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hDeltaNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hP0 : constantCoeff P = 0)
    (hP : C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
      ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = P)
    (hY : ∀ W, truncatedNorm ν r W (Y - 1) ≤ x) (ht : ν t ≤ A) (hc : ∀ i ∈ L, ν (c i) ≤ A) (he : ∀ i ∈ L, 1 ≤ e i)
    (hf : ∀ i ∈ L, f i ≤ K) (hg : ∀ i ∈ L, g i ≤ K) (ha : a ≤ K) (hb : b ≤ K) (hL : L.card ≤ K)
    (hineq : A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) ≤ δ) :
    ∀ W, truncatedNorm ν r W P ≤ δ := by
  have h2K : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hmono : ∀ n ≤ K, (n : ℝ) * 2 ^ n ≤ K * 2 ^ K := fun n hn =>
    mul_le_mul (by exact_mod_cast hn) (pow_le_pow_right₀ (by norm_num) hn) (by positivity) (by positivity)
  have hpow2 : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → ∀ n ≤ K, (1 + y) ^ n ≤ 2 ^ K := fun hy0 hy1 n hn =>
    (pow_le_pow_left₀ (by linarith) (by linarith) n).trans (pow_le_pow_right₀ (by norm_num) hn)
  intro W
  induction W with
  | zero =>
    simp [truncatedNorm, hP0]
    exact hDeltaNonneg
  | succ W ih =>
    set T := ∑ j ∈ range a, ((1 + P) ^ j - 1) with hTDef
    set S := ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i with hS4
    have hP1 : truncatedNorm ν r W ((1 + P) - 1) ≤ δ := by rwa [add_sub_cancel_left]
    have hT0 : constantCoeff T = 0 := by simp [hTDef, hP0]
    have hT : truncatedNorm ν r W T ≤ K * (K * 2 ^ K * δ) := by
      refine (truncated_norm_sum_le hr0 W _ _).trans ?_
      have hPointwise : ∀ j ∈ range a, truncatedNorm ν r W ((1 + P) ^ j - 1) ≤ K * 2 ^ K * δ := by
        intro j hj
        have hajNe : j ≤ K := (Finset.mem_range.mp hj).le.trans ha
        calc truncatedNorm ν r W ((1 + P) ^ j - 1) ≤ (1 + δ) ^ j - 1 := truncated_norm_pow_sub_one_le hr0 W hP1 j
          _ ≤ j * 2 ^ j * δ := one_add_pow_sub_one_le_mul_two_pow hDeltaNonneg hδ1 j
          _ ≤ K * 2 ^ K * δ := mul_le_mul_of_nonneg_right (hmono j hajNe) hDeltaNonneg
      refine (Finset.sum_le_sum hPointwise).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    have hPLe : truncatedNorm ν r (W + 1) (P * T) ≤ δ * (K * (K * 2 ^ K * δ)) :=
      (truncated_norm_succ_mul_le_of_const_zero hr0 W hP0 hT0).trans
        (mul_le_mul ih hT (truncated_norm_nonneg hr0 W T) hDeltaNonneg)
    have hTotalBound : truncatedNorm ν r (W + 1) (Y ^ b - 1) ≤ K * 2 ^ K * x :=
      calc truncatedNorm ν r (W + 1) (Y ^ b - 1) ≤ (1 + x) ^ b - 1 := truncated_norm_pow_sub_one_le hr0 (W + 1) (hY _) b
        _ ≤ b * 2 ^ b * x := one_add_pow_sub_one_le_mul_two_pow hx0 hx1 b
        _ ≤ K * 2 ^ K * x := mul_le_mul_of_nonneg_right (hmono b hb) hx0
    have hS : truncatedNorm ν r (W + 1) S ≤ K * (A * r * 2 ^ K * 2 ^ K) := by
      refine (truncated_norm_sum_le hr0 (W + 1) _ _).trans ?_
      have hPointwise : ∀ i ∈ L, truncatedNorm ν r (W + 1) (C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) ≤
          A * r * 2 ^ K * 2 ^ K := by
        intro i hi
        rw [show C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i = C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) by ring]
        have hFinitePlus : truncatedNorm ν r W (Y ^ f i) ≤ 2 ^ K :=
          (truncated_norm_pow_le_of_sub_one_le hr0 hν W (hY W) (f i)).trans (hpow2 hx0 hx1 _ (hf i hi))
        have hgPower : truncatedNorm ν r W ((1 + P) ^ g i) ≤ 2 ^ K :=
          (truncated_norm_pow_le_of_sub_one_le hr0 hν W hP1 (g i)).trans (hpow2 hDeltaNonneg hδ1 _ (hg i hi))
        have hProdBound : truncatedNorm ν r W (Y ^ f i * (1 + P) ^ g i) ≤ 2 ^ K * 2 ^ K :=
          (truncated_norm_mul_le hr0 W _ _).trans (mul_le_mul hFinitePlus hgPower (truncated_norm_nonneg hr0 W _) (by positivity))
        calc truncatedNorm ν r (W + 1) (C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)))
            ≤ ν (c i) * truncatedNorm ν r (W + 1) (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) :=
              weighted_norm_C_mul_le hr0 _ _ _
          _ ≤ A * (r * (2 ^ K * 2 ^ K)) :=
              mul_le_mul (hc i hi) ((truncated_norm_succ_X_pow_mul_le hr0 hr1 W (he i hi) _).trans
                (mul_le_mul_of_nonneg_left hProdBound hr0)) (truncated_norm_nonneg hr0 _ _) hA
          _ = A * r * 2 ^ K * 2 ^ K := by ring
      refine (Finset.sum_le_sum hPointwise).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    have hQ : truncatedNorm ν r (W + 1) ((Y ^ b - 1) - P * T - S) ≤
        K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K) :=
      (truncated_norm_sub_le hr0 _ _ _).trans (add_le_add ((truncated_norm_sub_le hr0 _ _ _).trans (add_le_add hTotalBound hPLe)) hS)
    rw [← hP]
    calc truncatedNorm ν r (W + 1) (C t * ((Y ^ b - 1) - P * T - S))
        ≤ ν t * truncatedNorm ν r (W + 1) ((Y ^ b - 1) - P * T - S) := weighted_norm_C_mul_le hr0 _ _ _
      _ ≤ A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) :=
          mul_le_mul ht hQ (truncated_norm_nonneg hr0 _ _) hA
      _ ≤ δ := hineq

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.RootCorrectionBounds
