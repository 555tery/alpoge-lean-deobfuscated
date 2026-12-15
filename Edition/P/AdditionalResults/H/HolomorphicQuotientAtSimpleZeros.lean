/- Reading edition
Extends a quotient across shared zeros using the ratio of derivatives and proves
differentiability and continuity when denominator zeros are simple.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation

open Complex Set Filter Topology

noncomputable def denominator_mul_inv_height_pow_le (g s : ℂ → ℂ) (z : ℂ) : ℂ :=
  if s z = 0 then deriv g z / deriv s z else g z / s z

theorem extended_quotient_of_ne_zero {g s : ℂ → ℂ} {z : ℂ} (h : s z ≠ 0) : denominator_mul_inv_height_pow_le g s z = g z / s z := by
  simp [denominator_mul_inv_height_pow_le, h]

theorem extended_quotient_of_zero {g s : ℂ → ℂ} {z : ℂ} (h : s z = 0) :
    denominator_mul_inv_height_pow_le g s z = deriv g z / deriv s z := by
  simp [denominator_mul_inv_height_pow_le, h]

theorem mul_extended_quotient {g s : ℂ → ℂ} {z : ℂ} (hg : s z = 0 → g z = 0) : s z * denominator_mul_inv_height_pow_le g s z = g z := by
  by_cases h : s z = 0
  · simp [h, hg h]
  · rw [extended_quotient_of_ne_zero h]; field_simp

theorem differentiable_at_extended_quotient {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U) {z : ℂ} (hz : z ∈ U)
    (hZero32 : s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableAt ℂ (denominator_mul_inv_height_pow_le g s) z := by
  have hUNhds : U ∈ 𝓝 z := hU.mem_nhds hz
  by_cases h0 : s z = 0
  · obtain ⟨hsDiff, hds⟩ := hZero32 h0
    have dg : DifferentiableOn ℂ (dslope g z) U := (Complex.differentiableOn_dslope hUNhds).2 hg
    have hDslopeDiff : DifferentiableOn ℂ (dslope s z) U := (Complex.differentiableOn_dslope hUNhds).2 hs
    have hdPrime : dslope s z z ≠ 0 := by rw [dslope_same]; exact hds
    have hcont : ContinuousAt (dslope s z) z := (hDslopeDiff.differentiableAt hUNhds).continuousAt
    have hEventually25 : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 := hcont.eventually_ne hdPrime
    have heq : denominator_mul_inv_height_pow_le g s =ᶠ[𝓝 z] fun w => dslope g z w / dslope s z w := by
      filter_upwards [hEventually25] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [extended_quotient_of_zero h0, dslope_same, dslope_same]
      · have hwzNe : w - z ≠ 0 := sub_ne_zero.2 hwz
        have hNeZero53 : s w ≠ 0 := by
          intro hNeZero53; apply hw
          rw [dslope_of_ne _ hwz, slope_def_module, hNeZero53, h0]; simp
        rw [extended_quotient_of_ne_zero hNeZero53, dslope_of_ne _ hwz, dslope_of_ne _ hwz, slope_def_module,
          slope_def_module, hsDiff, h0]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    exact ((dg.differentiableAt hUNhds).div (hDslopeDiff.differentiableAt hUNhds) hdPrime).congr_of_eventuallyEq heq
  · have hcont : ContinuousAt s z := (hs.differentiableAt hUNhds).continuousAt
    have hEventually25 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hcont.eventually_ne h0
    have heq : denominator_mul_inv_height_pow_le g s =ᶠ[𝓝 z] fun w => g w / s w := by
      filter_upwards [hEventually25] with w hw; rw [extended_quotient_of_ne_zero hw]
    exact ((hg.differentiableAt hUNhds).div (hs.differentiableAt hUNhds) h0).congr_of_eventuallyEq heq

theorem differentiable_on_extended_quotient {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (hZero32 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableOn ℂ (denominator_mul_inv_height_pow_le g s) U :=
  fun z hz => (differentiable_at_extended_quotient hU hg hs hz (hZero32 z hz)).differentiableWithinAt

theorem continuous_on_extended_quotient {g s : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (hCont15 : ContinuousOn g F) (hContS : Continuous s)
    (hZero32 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ F, z ∉ U → s z ≠ 0) : ContinuousOn (denominator_mul_inv_height_pow_le g s) F := by
  intro z hz
  by_cases hMemU8 : z ∈ U
  · exact (differentiable_at_extended_quotient hU hg hs hMemU8 (hZero32 z hMemU8)).continuousAt.continuousWithinAt
  · have h0 := hout z hz hMemU8
    have hEventually25 : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hContS.continuousAt.eventually_ne h0
    have heq : denominator_mul_inv_height_pow_le g s =ᶠ[𝓝[F] z] fun w => g w / s w := by
      filter_upwards [nhdsWithin_le_nhds hEventually25] with w hw; rw [extended_quotient_of_ne_zero hw]
    exact ((hCont15 z hz).div hContS.continuousAt.continuousWithinAt h0).congr_of_eventuallyEq heq
      (extended_quotient_of_ne_zero h0)

theorem diff_cont_on_cl_extended_quotient {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : Differentiable ℂ s)
    (hCont15 : ContinuousOn g (closure U))
    (hZero32 : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ closure U, z ∉ U → s z ≠ 0) : DiffContOnCl ℂ (denominator_mul_inv_height_pow_le g s) U :=
  ⟨differentiable_on_extended_quotient hU hg hs.differentiableOn hZero32,
    continuous_on_extended_quotient hU hg hs.differentiableOn hCont15 hs.continuous hZero32 hout⟩

end CyclicIsogenyBounds.PeriodMethod.AnalyticInterpolation
