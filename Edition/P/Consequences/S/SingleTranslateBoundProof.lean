/- Reading edition
Proves the single-translate bound statement by unpacking the disk estimates, step
comparisons and joint auxiliary data into an explicit bound for each constant C at least
one.
-/

module
public import P.Consequences.E.ExplicitModularPeriodAndDegreeBounds
public import P.Consequences.M.ModularPowerSeriesIndependence

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem single_translate_bound_of_disk_estimates : SingleTranslateBoundOfDiskEstimates := by
  intro C hC hSLeG hTop2 hLP hCP hIntegrable2 hSumMul
  obtain ⟨U, b', hStepLe2, hScaledSum4, hJoint3, hUAux6⟩ := hLP
  have hEval6 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hmax : max (C : ℝ) 1 = C := max_eq_left hEval6
  intro M w hM hw hinv m γ hinj
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have hYBound : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hSmallProd : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log ((C : ℝ) / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le hYBound).trans hEval6))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr hSmallProd)
    refine hSumMul C hC M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact ModularPowerSeriesIndependence.analyticOnNhd_of_hasSum_ball ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have hr0Lt : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := hCP u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 hr0Lt
  obtain ⟨Y, hYNonneg, hYBound, hYBound3⟩ := exists_height_avoiding_q_poly_zeros M hM B hB0
  have hYPos2 : 0 < Y := lt_of_lt_of_le (by positivity) hYNonneg
  obtain ⟨K₀, hK₀, hK⟩ := q_poly_le_mul_unipotent_on_segment M hM Y hYPos2 B
    fun τ hτ ↦ (hYBound3 τ hτ).2
  obtain ⟨ua_mem_univ, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨BoundedSubdatumReduction, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine hSumMul C hC M m Y (log 3 + 2 * log m + 2 * log (max ua_mem_univ 1 ^ m * max BoundedSubdatumReduction 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM hYNonneg hYBound fun D hD ↦ ?_
  have key := ModularPowerSeriesIndependence.log_counting_estimate hSLeG hTop2 hIntegrable2 (C :
      ℝ) U b' hStepLe2 hScaledSum4 hJoint3 hUAux6 M hM w u b
    hu hwu hb hinv m hm γ hinj B A hB0 hA hAB Y hYNonneg hYBound K₀ hK₀ hK (max ua_mem_univ 1) (max BoundedSubdatumReduction 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD
  rw [hmax] at key
  exact key

end ArithmeticResults
