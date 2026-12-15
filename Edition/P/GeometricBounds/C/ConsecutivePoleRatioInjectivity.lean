/- Reading edition
Uses geometric series estimates to prove nonvanishing and local injectivity of the ratio
of two monic Laurent series with consecutive pole orders and bounded coefficients.
-/

import Mathlib

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.ComplexBranchDifferentialBound.ConsecutivePoleEstimates

private theorem summable_of_coeff_norm_le_one {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun k : ℕ => c k * s ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) hs) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc k)

private theorem laurent_tsum_eq_shifted_tsum {a : ℕ} {y : ℂ⸨X⸩} (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) {s : ℂ}
    (hs : s ≠ 0) :
    ∑' n : ℤ, y.coeff n * s ^ n = s ^ (-(a : ℤ)) * ∑' k : ℕ, y.coeff ((k : ℤ) - a) * s ^ k := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - a := by
    intro i j hij
    simpa using hij
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · congr 1
    ext k
    rw [sub_eq_neg_add, zpow_add₀ hs, zpow_natCast]
    ring
  · intro n hn
    have hn' : y.coeff n ≠ 0 := left_ne_zero_of_mul hn
    have : -(a : ℤ) ≤ n := by
      by_contra h
      exact hn' (hy0 n (lt_of_not_ge h))
    refine ⟨(n + a).toNat, ?_⟩
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring

private theorem norm_tsum_sub_const_le {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖(∑' k : ℕ, c k * s ^ k) - c 0‖ ≤ ‖s‖ / (1 - ‖s‖) := by
  have hsum := summable_of_coeff_norm_le_one hc hs
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => ‖s‖ * ‖s‖ ^ k) (‖s‖ * (1 - ‖s‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hs).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (div_eq_mul_inv _ _).symm)
  rw [norm_mul, norm_pow, pow_succ']
  calc ‖c (k + 1)‖ * (‖s‖ * ‖s‖ ^ k) ≤ 1 * (‖s‖ * ‖s‖ ^ k) := by
        gcongr
        exact hc _
    _ = ‖s‖ * ‖s‖ ^ k := one_mul _

private theorem norm_tsum_sub_tsum_le {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s t : ℂ}
    (hs : ‖s‖ ≤ 1 / 20) (ht : ‖t‖ ≤ 1 / 20) :
    ‖(∑' k : ℕ, c k * s ^ k) - ∑' k : ℕ, c k * t ^ k‖ ≤ 10 / 9 * ‖s - t‖ := by
  have hs1 : ‖s‖ < 1 := by linarith
  have htLower : ‖t‖ < 1 := by linarith
  have hS := summable_of_coeff_norm_le_one hc hs1
  have hT := summable_of_coeff_norm_le_one hc htLower
  rw [hS.tsum_eq_zero_add, hT.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  rw [add_sub_add_left_eq_sub,
    ← ((summable_nat_add_iff 1).mpr hS).tsum_sub ((summable_nat_add_iff 1).mpr hT)]
  have hg : HasSum (fun k : ℕ => ‖s - t‖ * (1 / 10 : ℝ) ^ k) (‖s - t‖ * (1 - 1 / 10)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (by ring))
  rw [← mul_sub, norm_mul, ← geom_sum₂_mul, norm_mul]
  have hGeom : ‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 10 : ℝ) ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have hPointwise : ∀ i ∈ Finset.range (k + 1), ‖s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 20 : ℝ) ^ k := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖s‖ ^ i * ‖t‖ ^ (k + 1 - 1 - i) ≤ (1 / 20 : ℝ) ^ i * (1 / 20 : ℝ) ^ (k + 1 - 1 - i) := by
            gcongr
        _ = (1 / 20 : ℝ) ^ k := by
            rw [← pow_add]
            congr 1
            omega
    refine (Finset.sum_le_card_nsmul _ _ _ hPointwise).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc ((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ k ≤ 2 ^ k * (1 / 20 : ℝ) ^ k := by gcongr
      _ = (1 / 10 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc ‖c (k + 1)‖ * (‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ * ‖s - t‖)
      ≤ 1 * ((1 / 10 : ℝ) ^ k * ‖s - t‖) := by
        gcongr
        exact hc _
    _ = ‖s - t‖ * (1 / 10 : ℝ) ^ k := by ring

theorem monic_laurent_tsum_ne_zero {k : ℕ} {z : ℂ⸨X⸩} (hz : z.coeff (-(k : ℤ)) = 1) (hZero : ∀ n < -(k : ℤ), z.coeff n = 0)
    (hLt : ∀ n, ‖z.coeff n‖ ≤ 1) {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 2) :
    ∑' n : ℤ, z.coeff n * s ^ n ≠ 0 := by
  rw [laurent_tsum_eq_shifted_tsum hZero hs0]
  refine mul_ne_zero (zpow_ne_zero _ hs0) fun h0 => ?_
  have hb := norm_tsum_sub_const_le (c := fun j : ℕ => z.coeff ((j : ℤ) - k)) (fun j => hLt _)
    (s := s) (by linarith)
  simp only [Nat.cast_zero, zero_sub, hz] at hb
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  have hpos : 0 < 1 - ‖s‖ := by linarith
  rw [le_div_iff₀ hpos] at hb
  linarith

theorem eq_of_consecutive_pole_cross_mul_eq {a : ℕ} {y z : ℂ⸨X⸩} (hy : y.coeff (-(a : ℤ)) = 1)
    (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) (hz : z.coeff (-((a + 1 : ℕ) : ℤ)) = 1)
    (hZero : ∀ n < -((a + 1 : ℕ) : ℤ), z.coeff n = 0) (hy1 : ∀ n, ‖y.coeff n‖ ≤ 1)
    (hLt : ∀ n, ‖z.coeff n‖ ≤ 1) {s t : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 20) (hPos12 : t ≠ 0)
    (ht : ‖t‖ < 1 / 20)
    (h : (∑' n : ℤ, y.coeff n * s ^ n) * (∑' n : ℤ, z.coeff n * t ^ n) =
      (∑' n : ℤ, y.coeff n * t ^ n) * (∑' n : ℤ, z.coeff n * s ^ n)) : s = t := by
  set constantFamily2 : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - a) with hCoeff3
  set matrixCentralizer : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - ((a + 1 : ℕ) : ℤ)) with hcz
  have hyBound9 : ∀ j, ‖constantFamily2 j‖ ≤ 1 := fun j => hy1 _
  have hzBound7 : ∀ j, ‖matrixCentralizer j‖ ≤ 1 := fun j => hLt _
  have hyZero : constantFamily2 0 = 1 := by simp [hCoeff3, hy]
  have hzZero : matrixCentralizer 0 = 1 := by simp only [hcz, Nat.cast_zero, zero_sub]; exact hz
  rw [laurent_tsum_eq_shifted_tsum hy0 hs0, laurent_tsum_eq_shifted_tsum hy0 hPos12, laurent_tsum_eq_shifted_tsum hZero hs0,
    laurent_tsum_eq_shifted_tsum hZero hPos12] at h
  set falseTags := ∑' k : ℕ, constantFamily2 k * s ^ k
  set coordY := ∑' k : ℕ, constantFamily2 k * t ^ k
  set scaledOrbitSet := ∑' k : ℕ, matrixCentralizer k * s ^ k
  set zFamily := ∑' k : ℕ, matrixCentralizer k * t ^ k
  have hAtomCount2 : s ^ (-(a : ℤ)) = s * s ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ hs0]; congr 1; push_cast; ring
  have hStable : t ^ (-(a : ℤ)) = t * t ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ hPos12]; congr 1; push_cast; ring
  rw [hAtomCount2, hStable] at h
  have hu : s ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
  have hWitness : t ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hPos12
  have key : s * falseTags * zFamily = t * coordY * scaledOrbitSet := by
    have : s ^ (-((a + 1 : ℕ) : ℤ)) * t ^ (-((a + 1 : ℕ) : ℤ)) * (s * falseTags * zFamily - t * coordY * scaledOrbitSet) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_ne_zero hu hWitness)
    · exact sub_eq_zero.mp h1
  have hs' : ‖s‖ ≤ 1 / 20 := hs.le
  have ht' : ‖t‖ ≤ 1 / 20 := ht.le
  have hUpper : ∀ w : ℂ, ‖w‖ ≤ 1 / 20 → ‖w‖ / (1 - ‖w‖) ≤ 1 / 19 := by
    intro w hw
    rw [div_le_iff₀ (by linarith)]
    linarith
  have b1 : ‖falseTags - 1‖ ≤ 1 / 19 := by
    have := norm_tsum_sub_const_le hyBound9 (s := s) (by linarith); rw [hyZero] at this
    exact this.trans (hUpper s hs')
  have b2 : ‖zFamily - 1‖ ≤ 1 / 19 := by
    have := norm_tsum_sub_const_le hzBound7 (s := t) (by linarith); rw [hzZero] at this
    exact this.trans (hUpper t ht')
  have first_index_card_le_two_pow_T : ‖scaledOrbitSet - 1‖ ≤ 1 / 19 := by
    have := norm_tsum_sub_const_le hzBound7 (s := s) (by linarith); rw [hzZero] at this
    exact this.trans (hUpper s hs')
  have l1 : ‖coordY - falseTags‖ ≤ 10 / 9 * ‖s - t‖ := by
    rw [norm_sub_rev]; exact norm_tsum_sub_tsum_le hyBound9 hs' ht'
  have routing_lower_bound : ‖scaledOrbitSet - zFamily‖ ≤ 10 / 9 * ‖s - t‖ := norm_tsum_sub_tsum_le hzBound7 hs' ht'
  have hNormLower6 : 18 / 19 ≤ ‖falseTags‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - falseTags); simp at this
    rw [norm_sub_rev] at b1; linarith [norm_sub_rev (1 : ℂ) falseTags]
  have hNormUpper3 : ‖falseTags‖ ≤ 20 / 19 := by
    have := norm_le_insert' falseTags 1; simp at this; linarith
  have hZNormLower : 18 / 19 ≤ ‖zFamily‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - zFamily); simp at this
    linarith [norm_sub_rev (1 : ℂ) zFamily]
  have hZNormUpper : ‖scaledOrbitSet‖ ≤ 20 / 19 := by
    have := norm_le_insert' scaledOrbitSet 1; simp at this; linarith
  have pairedWordEquiv : (s - t) * (falseTags * zFamily) = t * ((coordY - falseTags) * scaledOrbitSet + falseTags * (scaledOrbitSet - zFamily)) := by
    linear_combination key
  have hn := congrArg norm pairedWordEquiv
  rw [norm_mul, norm_mul, norm_mul] at hn
  have hd : ‖(coordY - falseTags) * scaledOrbitSet + falseTags * (scaledOrbitSet - zFamily)‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) * 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 : ‖coordY - falseTags‖ * ‖scaledOrbitSet‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) :=
      mul_le_mul l1 hZNormUpper (norm_nonneg _) (by positivity)
    have e2 : ‖falseTags‖ * ‖scaledOrbitSet - zFamily‖ ≤ 20 / 19 * (10 / 9 * ‖s - t‖) :=
      mul_le_mul hNormUpper3 routing_lower_bound (norm_nonneg _) (by norm_num)
    linarith
  have hProdBound : 18 / 19 * (18 / 19) ≤ ‖falseTags‖ * ‖zFamily‖ :=
    mul_le_mul hNormLower6 hZNormLower (by norm_num) (norm_nonneg _)
  have hst : ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) := by
    calc ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ ‖s - t‖ * (‖falseTags‖ * ‖zFamily‖) :=
          mul_le_mul_of_nonneg_left hProdBound (norm_nonneg _)
      _ = ‖t‖ * ‖(coordY - falseTags) * scaledOrbitSet + falseTags * (scaledOrbitSet - zFamily)‖ := hn
      _ ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) :=
          mul_le_mul ht' hd (norm_nonneg _) (by norm_num)
  have : ‖s - t‖ = 0 := by nlinarith [norm_nonneg (s - t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.ComplexBranchDifferentialBound.ConsecutivePoleEstimates
