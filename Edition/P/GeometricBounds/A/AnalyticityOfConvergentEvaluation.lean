/- Reading edition
Shows that evaluations of convergent Laurent series are holomorphic on the punctured disk,
have countable zeros when nonzero, and extend holomorphically across zero without negative
terms.
-/

import P.GeometricBounds.A.AbsolutelyConvergentLaurentEvaluation
import P.GeometricBounds.L.LaurentDifferentiationAndLeadingLimits
import P.GeometricBounds.R.RemovableSingularitiesOnComplexDisks

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace ArithmeticCore.MilnorWood2.Approximation3.ComplexBranchEstimates.ConvergentLaurentAlgebra.Analyticity

open ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.ComplexBranchDifferentialBound LaurentEvaluation

theorem eval_ne_zero_near_zero {y : ℂ⸨X⸩} (hy : y ∈ convergentLaurentAlgebra) (hy0 : y ≠ 0) :
    ∃ ε > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → evalAt4 y s ≠ 0 := by
  have hk : ∀ n < y.order, y.coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have hT := LaurentDifferentiation.tendsto_rescaled_laurent_sum hy y.order hk
  have hRealization := hT.eventually_ne
    (HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hy0).symm)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hRealization
  obtain ⟨ε, hε, hNonzero⟩ := hRealization
  refine ⟨ε, hε, fun s hs hEpsProductBound h => ?_⟩
  have := hNonzero (by rwa [dist_zero_right]) hs
  exact this (by rw [show (∑' n : ℤ, y.coeff n * s ^ n) = evalAt4 y s from rfl, h, zero_mul])

theorem eq_zero_of_eval_vanish_near_zero {y : ℂ⸨X⸩} (hy : y ∈ convergentLaurentAlgebra) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → evalAt4 y s = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨δ, hδ, hNonzero⟩ := eval_ne_zero_near_zero hy hy0
  set t : ℝ := min ε δ / 2 with ht
  have hPos12 : 0 < t := by positivity
  have htEps : t < ε := by have := min_le_left ε δ; linarith
  have htLt : t < δ := by have := min_le_right ε δ; linarith
  have htSpec : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg hPos12.le]
  have hs0 : (t : ℂ) ≠ 0 := by exact_mod_cast hPos12.ne'
  exact hNonzero t hs0 (by rw [htSpec]; exact htLt) (h t hs0 (by rw [htSpec]; exact htEps))

theorem eval_differentiableOn {y : ℂ⸨X⸩} (hy : y ∈ convergentLaurentAlgebra) :
    DifferentiableOn ℂ (evalAt4 y) (ball 0 1 \ {0}) := fun _ hs =>
  (LaurentDifferentiation.has_deriv_at_laurent_sum hy hs.2
    (mem_ball_zero_iff.mp hs.1)).differentiableAt.differentiableWithinAt

theorem zeros_countable {y : ℂ⸨X⸩} (hy : y ∈ convergentLaurentAlgebra) (hy0 : y ≠ 0) :
    {s ∈ ball (0 : ℂ) 1 \ {0} | evalAt4 y s = 0}.Countable := by
  have hiso := DiskSingularities.isolated_zeros_of_nonvanishing_near_zero one_pos (eval_differentiableOn hy)
    (eval_ne_zero_near_zero hy hy0)
  have hc := DiskSingularities.countable_discrete_ball_inter (r := 1) (S := {t | evalAt4 y t = 0})
    fun s hs => hiso s hs
  refine hc.mono ?_
  intro s hs
  exact ⟨hs.1.1, hs.2⟩

theorem differentiableOn_update_zero {y : ℂ⸨X⸩} (hy : y ∈ convergentLaurentAlgebra)
    (h0 : ∀ n < 0, y.coeff n = 0) :
    DifferentiableOn ℂ (Function.update (evalAt4 y) 0 (y.coeff 0)) (ball 0 1) := by
  have hT : Tendsto (evalAt4 y) (𝓝[≠] 0) (𝓝 (y.coeff 0)) := by
    have := LaurentDifferentiation.tendsto_rescaled_laurent_sum hy 0 h0
    simp only [neg_zero, zpow_zero, mul_one] at this
    exact this
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ ({0} : Set ℂ) := by
    intro s _
    by_cases hs : s = 0
    · exact ⟨1, one_pos, fun t _ htSpec => by rw [hs] at htSpec; exact htSpec⟩
    · refine ⟨‖s‖, norm_pos_iff.mpr hs, fun t ht _ hStable => ?_⟩
      rw [Set.mem_singleton_iff] at hStable
      rw [hStable, mem_ball, dist_zero_left] at ht
      exact lt_irrefl _ ht
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ {0}, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s → ‖evalAt4 y t‖ ≤ C := by
    rintro s ⟨-, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have hRealization := hT.norm.eventually (gt_mem_nhds (lt_add_one ‖y.coeff 0‖))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hRealization
    obtain ⟨ε, hε, hle⟩ := hRealization
    exact ⟨ε, hε, ‖y.coeff 0‖ + 1, fun t ht htSpec => (hle ht htSpec).le⟩
  obtain ⟨g, hg, hgf⟩ := DiskSingularities.exists_holomorphic_extension2 hS
    (eval_differentiableOn hy) hb
  have hg0 : g 0 = y.coeff 0 := by
    have hc : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
      ((hg 0 (mem_ball_self one_pos)).continuousWithinAt.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : evalAt4 y =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
        with t ht hStable
      exact (hgf t ⟨ht.2, hStable⟩).symm
    exact tendsto_nhds_unique hc (hT.congr' heq)
  refine hg.congr fun s hs => ?_
  by_cases hs0 : s = 0
  · subst hs0
    rw [Function.update_self, hg0]
  · rw [Function.update_of_ne hs0]
    exact (hgf s ⟨hs, hs0⟩).symm

end ArithmeticCore.MilnorWood2.Approximation3.ComplexBranchEstimates.ConvergentLaurentAlgebra.Analyticity
