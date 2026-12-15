/- Reading edition
Combines a complex period lower bound with an invariant size estimate in terms of Δ and j
to derive a Faltings height comparison.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Real Module

private lemma invariant_size_le_disc_mul_max_j (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    invariantSize W ≤ 1729 * ‖W.Δ‖ * max 1 ‖W.c₄ ^ 3 / W.Δ‖ := by
  have hNormDeltaPos : 0 < ‖W.Δ‖ := norm_pos_iff.mpr hΔ
  have hj : ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ = ‖W.c₄‖ ^ 3 := by
    rw [norm_div, norm_pow, div_mul_cancel₀ _ hNormDeltaPos.ne']
  have h1 : (1 : ℝ) ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_left _ _
  have h2 : ‖W.c₄ ^ 3 / W.Δ‖ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_right _ _
  have h6 : ‖W.c₆‖ ^ 2 ≤ ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
    have hc : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    calc ‖W.c₆‖ ^ 2 = ‖W.c₄ ^ 3 - 1728 * W.Δ‖ := by rw [← norm_pow, hc]
      _ ≤ ‖W.c₄ ^ 3‖ + ‖(1728 : ℂ) * W.Δ‖ := norm_sub_le _ _
      _ = ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
        rw [norm_pow, norm_mul]
        norm_num
  unfold invariantSize
  apply max_le
  · nlinarith
  · nlinarith

private lemma invariant_size_pos_of_discr_ne_zero2 (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) : 0 < invariantSize W := by
  by_contra! h
  have h4 : W.c₄ = 0 := norm_eq_zero.mp <| (pow_eq_zero_iff three_ne_zero).mp <|
    le_antisymm ((le_max_left _ _).trans h) (by positivity)
  have h6 : W.c₆ = 0 := norm_eq_zero.mp <| (pow_eq_zero_iff two_ne_zero).mp <|
    le_antisymm ((le_max_right _ _).trans h) (by positivity)
  have hc := W.c_relation
  rw [h4, h6] at hc
  exact hΔ (by simpa using hc)

private lemma neg_log_disc_area_pow_le_log_max_j (hA : ComplexPeriodLowerBound) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    -log (‖W.Δ‖ * importedCurveArea W ^ 6) ≤ log (max 1 ‖W.c₄ ^ 3 / W.Δ‖) + log 1729 := by
  have hS := invariant_size_pos_of_discr_ne_zero2 W hΔ
  have hNormDeltaPos : 0 < ‖W.Δ‖ := norm_pos_iff.mpr hΔ
  have hAW := hA W hΔ
  have hr : 0 < invariantSize W ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS _
  have h6 : (invariantSize W ^ (-(1 / 6 : ℝ))) ^ 6 = (invariantSize W)⁻¹ := by
    rw [← rpow_mul_natCast hS.le, ← rpow_neg_one]
    norm_num
  have hInvLe : (invariantSize W)⁻¹ ≤ importedCurveArea W ^ 6 := by
    rw [← h6]
    exact pow_le_pow_left₀ hr.le hAW 6
  have hq : 0 < ‖W.Δ‖ * (invariantSize W)⁻¹ := mul_pos hNormDeltaPos (inv_pos.mpr hS)
  have hm : (0 : ℝ) < max 1 ‖W.c₄ ^ 3 / W.Δ‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hle : -log (‖W.Δ‖ * importedCurveArea W ^ 6) ≤ -log (‖W.Δ‖ * (invariantSize W)⁻¹) := by
    apply neg_le_neg
    exact log_le_log hq (mul_le_mul_of_nonneg_left hInvLe hNormDeltaPos.le)
  have hsize : invariantSize W * (‖W.Δ‖)⁻¹ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * 1729 := by
    rw [mul_inv_le_iff₀ hNormDeltaPos]
    linarith [invariant_size_le_disc_mul_max_j W hΔ]
  calc -log (‖W.Δ‖ * importedCurveArea W ^ 6) ≤ -log (‖W.Δ‖ * (invariantSize W)⁻¹) := hle
    _ = log (invariantSize W * (‖W.Δ‖)⁻¹) := by
      rw [← log_inv, mul_inv, inv_inv, mul_comm]
    _ ≤ log (max 1 ‖W.c₄ ^ 3 / W.Δ‖ * 1729) :=
      log_le_log (mul_pos hS (inv_pos.mpr hNormDeltaPos)) hsize
    _ = log (max 1 ‖W.c₄ ^ 3 / W.Δ‖) + log 1729 := log_mul hm.ne' (by norm_num)

theorem faltings_comparison_of_period_lower : FaltingsComparisonOfPeriodLower := by
  intro hA F _ _ W hΔ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hcard : (Fintype.card (F →+* ℂ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.Embeddings.card F ℂ
  have hloc : ∀ σ : F →+* ℂ, -log (‖σ W.Δ‖ * importedCurveArea (W.map σ) ^ 6) ≤
      log (max 1 ‖σ (jInv2 W)‖) + log 1729 := by
    intro σ
    have hMapDeltaNe : (W.map σ).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero σ).mpr hΔ
    have key := neg_log_disc_area_pow_le_log_max_j hA (W.map σ) hMapDeltaNe
    have hj : σ (jInv2 W) = (W.map σ).c₄ ^ 3 / (W.map σ).Δ := by
      simp [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
    rw [hj, ← WeierstrassCurve.map_Δ]
    exact key
  have hsum : -(∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * importedCurveArea (W.map σ) ^ 6)) ≤
      (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖)) + finrank ℚ F * log 1729 := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hloc σ
  unfold faltingsHeight naiveCurveHeight2
  have hLogLe : -(∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * importedCurveArea (W.map σ) ^ 6)) / finrank ℚ F ≤
      (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖)) / finrank ℚ F + log 1729 := by
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  rw [neg_div] at hLogLe
  linarith

end ArithmeticResults
