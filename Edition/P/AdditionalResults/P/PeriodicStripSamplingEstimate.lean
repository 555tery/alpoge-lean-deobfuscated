/- Reading edition
Derives an explicit bound for a periodic holomorphic function near the real axis from its
strip bound and samples on an odd grid.
-/

import Mathlib
import P.AdditionalResults.P.PeriodicFourierInterpolationKernel

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation

open Complex Set Filter Topology Metric

theorem strip_bound_of_odd_grid_samples : CyclicIsogenyBounds.PeriodMethod.A.PeriodicStripSamplingBound := by
  intro φ Y M ε n hodd hYPos hε hd hper hM hApprox t ht
  obtain ⟨p, hp⟩ := hodd
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hYPos
  have hMNonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp; linarith))
  have hClosureStrip : closure (im ⁻¹' Ioo (-Y) Y) = {t : ℂ | |t.im| ≤ Y} := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
    ext z; simp [abs_le]
  have hUo : IsOpen (im ⁻¹' Ioo (-Y) Y) := isOpen_Ioo.preimage continuous_im
  have hUS : im ⁻¹' Ioo (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by rw [← hClosureStrip]; exact subset_closure
  have hInterpDiff : Differentiable ℂ (periodicInterpolant φ p n) := by unfold periodicInterpolant fourierKernel; fun_prop
  have hSineDiff : Differentiable ℂ (gridSine n) := fun z => (has_deriv_at_grid_sine n z).differentiableAt
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => φ w - periodicInterpolant φ p n w := ⟨_, rfl⟩
  have hgd : DifferentiableOn ℂ g (im ⁻¹' Ioo (-Y) Y) := by
    rw [hg]; exact (hd.mono hUS).sub hInterpDiff.differentiableOn
  have hgContOn : ContinuousOn g (closure (im ⁻¹' Ioo (-Y) Y)) := by
    rw [hClosureStrip, hg]; exact hd.continuousOn.sub hInterpDiff.continuous.continuousOn
  have hgPeriodic : ∀ w : ℂ, |w.im| ≤ Y → g (w + 1) = g w := by
    intro w hw; rw [hg]; simp only [periodic_interpolant_add_one, hper w hw]
  have hgZeroAtZeros : ∀ z, gridSine n z = 0 → g z = 0 := by
    intro z hz; rw [hg]; exact (error_vanishes_at_grid_sine_zero φ hp hY.le hper hz).1
  have hZerosInStrip : ∀ z, gridSine n z = 0 → z ∈ im ⁻¹' Ioo (-Y) Y := by
    intro z hz
    have := (error_vanishes_at_grid_sine_zero φ hp hY.le hper hz).2
    simp only [mem_preimage, mem_Ioo, this]; constructor <;> linarith
  have hZeroData : ∀ z ∈ im ⁻¹' Ioo (-Y) Y, gridSine n z = 0 → g z = 0 ∧ deriv (gridSine n) z ≠ 0 :=
    fun z _ hz => ⟨hgZeroAtZeros z hz, deriv_grid_sine_ne_zero_at_zero hn hz⟩
  have hout : ∀ z ∈ closure (im ⁻¹' Ioo (-Y) Y), z ∉ im ⁻¹' Ioo (-Y) Y → gridSine n z ≠ 0 :=
    fun z _ hz h0 => hz (hZerosInStrip z h0)
  have hQuotAnalytic := diff_cont_on_cl_extended_quotient hUo hgd hSineDiff hgContOn hZeroData hout
  have hcont : ContinuousOn (denominator_mul_inv_height_pow_le g (gridSine n)) {t : ℂ | |t.im| ≤ Y} := hClosureStrip ▸ hQuotAnalytic.continuousOn
  have hanti : ∀ u : ℂ, |u.im| ≤ Y → denominator_mul_inv_height_pow_le g (gridSine n) (u + 1) = - denominator_mul_inv_height_pow_le g (gridSine n) u := by
    intro u hu
    by_cases hs0 : gridSine n u = 0
    · have hgAtZero := hZerosInStrip u hs0
      have hs1 : gridSine n (u + 1) = 0 := by rw [gridSine_add_one hp, hs0, neg_zero]
      rw [extended_quotient_of_zero hs1, extended_quotient_of_zero hs0]
      have hDerivPeriodic : deriv g (u + 1) = deriv g u := by
        rw [← deriv_comp_add_const]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hUo.mem_nhds hgAtZero] with x hx
        exact hgPeriodic x (hUS hx)
      rw [hDerivPeriodic, deriv_grid_sine_add_one_of_odd hp, div_neg]
    · have hs1 : gridSine n (u + 1) ≠ 0 := by rw [gridSine_add_one hp]; exact neg_ne_zero.2 hs0
      rw [extended_quotient_of_ne_zero hs1, extended_quotient_of_ne_zero hs0,           hgPeriodic u hu, gridSine_add_one hp, div_neg]
  have hNormPeriodic : ∀ m : ℕ, ∀ u : ℂ, |u.im| ≤ Y → ‖denominator_mul_inv_height_pow_le g (gridSine n) (u + m)‖ = ‖denominator_mul_inv_height_pow_le g (gridSine n) u‖ := by
    intro m
    induction m with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      have hk : |(u + (k : ℂ)).im| ≤ Y := by simpa using hu
      rw [Nat.cast_succ, ← add_assoc, hanti _ hk, norm_neg, ih u hu]

  obtain ⟨quotBound, hQuotBound⟩ : ∃ quotBound : ℝ, ∀ z ∈ (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y), ‖denominator_mul_inv_height_pow_le g (gridSine n) z‖ ≤ quotBound := by
    have hRectSubsetStrip : re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by
      intro z hz; simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      show |z.im| ≤ Y
      exact abs_le.2 hz.2
    have hCompact : IsCompact (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y) := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)) ?_
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + Y)).subset ?_
      intro z hz
      simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have h1 : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, hz.1.2⟩
      have h2 : |z.im| ≤ Y := abs_le.2 hz.2
      linarith
    exact hCompact.exists_bound_of_continuousOn (hcont.mono hRectSubsetStrip)
  have hbound : ∀ z : ℂ, |z.im| ≤ Y → ‖denominator_mul_inv_height_pow_le g (gridSine n) z‖ ≤ quotBound := by
    intro z hz
    have hFracMem : z - (⌊z.re⌋ : ℂ) ∈ re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y := by
      have h1 := Int.floor_le z.re
      have h2 := Int.lt_floor_add_one z.re
      simp only [mem_inter_iff, mem_preimage, mem_Icc, Complex.sub_re, Complex.sub_im,
        Complex.intCast_re, Complex.intCast_im, sub_zero]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hz⟩
    have hShiftIm : |(z - (⌊z.re⌋ : ℂ)).im| ≤ Y := by simpa using hz
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg ⌊z.re⌋
    · have : z = (z - (⌊z.re⌋ : ℂ)) + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [this, hNormPeriodic m _ hShiftIm]; exact hQuotBound _ hFracMem
    · have : z - (⌊z.re⌋ : ℂ) = z + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [← hNormPeriodic m z hz, ← this]; exact hQuotBound _ hFracMem
  have hSinhPos : 0 < Real.sinh (Real.pi * n * Y) := Real.sinh_pos_iff.2 (by positivity)
  have hEdgeBound : ∀ z : ℂ, |z.im| = Y →
      ‖denominator_mul_inv_height_pow_le g (gridSine n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hSineNorm := abs_sinh_le_norm_grid_sine n z
    have habs : |Real.sinh (Real.pi * n * z.im)| = Real.sinh (Real.pi * n * Y) := by
      rcases abs_eq (hY.le) |>.1 hz with h | h
      · rw [h, abs_of_pos hSinhPos]
      · rw [h, mul_neg, Real.sinh_neg, abs_neg, abs_of_pos hSinhPos]
    rw [habs] at hSineNorm
    have hs0 : gridSine n z ≠ 0 := by intro h0; rw [h0, norm_zero] at hSineNorm; linarith
    rw [extended_quotient_of_ne_zero hs0, norm_div]
    have hgNormLe : ‖g z‖ ≤ M + n * ε * Real.exp (Real.pi * n * Y) := by
      rw [hg]
      have h1 := norm_sub_le (φ z) (periodicInterpolant φ p n z)
      have h2 := hM z (le_of_eq hz)
      have h3 := norm_periodic_interpolant_le φ hp hApprox z
      have h4 : Real.exp (2 * Real.pi * p * |z.im|) ≤ Real.exp (Real.pi * n * Y) := by
        apply Real.exp_le_exp.2
        rw [hz]
        have : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
        rw [this]; nlinarith [Real.pi_pos]
      have h5 : n * ε * Real.exp (2 * Real.pi * p * |z.im|) ≤ n * ε * Real.exp (Real.pi * n * Y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      simp only
      linarith
    have hA : 0 ≤ M + n * ε * Real.exp (Real.pi * n * Y) := le_trans (norm_nonneg _) hgNormLe
    rw [div_le_div_iff₀ (by linarith) hSinhPos]
    nlinarith [norm_nonneg (g z), mul_le_mul_of_nonneg_left hSineNorm hA]
  have hPL : ∀ z : ℂ, |z.im| ≤ Y →
      ‖denominator_mul_inv_height_pow_le g (gridSine n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hz' := abs_le.1 hz
    refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) hQuotAnalytic ?_ ?_ ?_ hz'.1 hz'.2
    · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
      simp only [zero_mul, Real.exp_zero]
      refine Asymptotics.IsBigO.of_bound quotBound ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      rw [norm_one, mul_one]; exact hbound w (hUS hw)
    · intro w hw; exact hEdgeBound w (by rw [hw, abs_neg, abs_of_pos hY])
    · intro w hw; exact hEdgeBound w (by rw [hw, abs_of_pos hY])

  have htS : |t.im| ≤ Y := ht.trans hYPos
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    have := (le_div_iff₀ hnR).1 ht; linarith
  have hDecomp : φ t = periodicInterpolant φ p n t + gridSine n t * denominator_mul_inv_height_pow_le g (gridSine n) t := by
    rw [mul_extended_quotient (hgZeroAtZeros t), hg]; ring
  have hInterpBound : ‖periodicInterpolant φ p n t‖ ≤ 24 * n * ε := by
    refine (norm_periodic_interpolant_le φ hp hApprox t).trans ?_
    have h1 : Real.exp (2 * Real.pi * p * |t.im|) ≤ Real.exp Real.pi := by
      apply Real.exp_le_exp.2
      have hnn : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
      have : (2 * p : ℝ) * |t.im| ≤ 1 := by rw [hnn] at hnt; nlinarith [abs_nonneg t.im]
      nlinarith [Real.pi_pos]
    have h2 := exp_pi_lt_twenty_three_point_five
    calc n * ε * Real.exp (2 * Real.pi * p * |t.im|) ≤ n * ε * 24 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 24 * n * ε := by ring
  have hst : ‖gridSine n t‖ ≤ 12 := by
    refine (norm_grid_sine_le_cosh n t).trans (le_trans (Real.cosh_le_cosh.2 ?_) cosh_pi_le_twelve)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hnR]
    nlinarith [Real.pi_pos]
  have hPLApplied := hPL t htS
  rw [hDecomp]
  calc ‖periodicInterpolant φ p n t + gridSine n t * denominator_mul_inv_height_pow_le g (gridSine n) t‖
      ≤ ‖periodicInterpolant φ p n t‖ + ‖gridSine n t‖ * ‖denominator_mul_inv_height_pow_le g (gridSine n) t‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 24 * n * ε + 12 * ((M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)) :=
        add_le_add hInterpBound (mul_le_mul hst hPLApplied (norm_nonneg _) (by norm_num))
    _ = 24 * n * ε + 12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
        rw [mul_div_assoc]

end CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation

namespace CyclicIsogenyBounds.PeriodMethod

theorem periodic_strip_sampling_bound : CyclicIsogenyBounds.PeriodMethod.A.PeriodicStripSamplingBound := CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation.strip_bound_of_odd_grid_samples

end CyclicIsogenyBounds.PeriodMethod
