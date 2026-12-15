/- Reading edition
Extends locally bounded holomorphic functions across discrete exceptional sets, proves
those sets countable, and establishes isolated zeros on punctured disks under a
nonvanishing hypothesis.
-/

import Mathlib

open Set Filter Topology Metric

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.ComplexBranchDifferentialBound.DiskSingularities

private theorem isPreconnected_punctured_ball2 (r : ℝ) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have himage : ball (0 : ℂ) r \ {0} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext s
    simp only [Set.mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff, mem_image, mem_prod, mem_Ioo,
      mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨hs, hs0⟩
      exact ⟨‖s‖, Complex.arg s, ⟨norm_pos_iff.2 hs0, hs⟩, Complex.norm_mul_exp_arg_mul_I s⟩
    · rintro ⟨a, b, ⟨ha, har⟩, rfl⟩
      have hn : ‖(a : ℂ) * Complex.exp (b * Complex.I)‖ = a := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
      refine ⟨by rw [hn]; exact har, fun h => ?_⟩
      rw [h, norm_zero] at hn
      exact ha.ne hn
  rw [himage]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

theorem exists_holomorphic_extension2 {f : ℂ → ℂ} {r : ℝ} {S : Set ℂ}
    (hS : ∀ s ∈ ball (0 : ℂ) r, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S)
    (hf : DifferentiableOn ℂ f (ball 0 r \ S))
    (hb : ∀ s ∈ ball (0 : ℂ) r ∩ S, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s → ‖f t‖ ≤ C) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧ ∀ s ∈ ball (0 : ℂ) r \ S, g s = f s := by
  classical
  refine ⟨fun s => if s ∈ S then limUnder (𝓝[≠] s) f else f s, ?_, fun s hs => by simp [hs.2]⟩
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨ε, hε, hiso⟩ := hS s hs
  obtain ⟨δ₀, hδ₀, hBallSubset6⟩ := Metric.isOpen_iff.1 isOpen_ball s hs
  by_cases hsS : s ∈ S
  · obtain ⟨ε', hε', C, hC⟩ := hb s ⟨hs, hsS⟩
    set δ := min (min ε ε') δ₀ with hδ
    have hDeltaPos2 : 0 < δ := lt_min (lt_min hε hε') hδ₀
    have hDeltaEps : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hDeltaLeEpsilon : δ ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
    have hδr : ball s δ ⊆ ball 0 r := (ball_subset_ball (min_le_right _ _)).trans hBallSubset6
    have hsub : ball s δ \ {s} ⊆ ball 0 r \ S := fun t ht =>
      ⟨hδr ht.1, hiso t (ball_subset_ball hDeltaEps ht.1) ht.2⟩
    have hd : DifferentiableOn ℂ (Function.update f s (limUnder (𝓝[≠] s) f)) (ball s δ) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds s hDeltaPos2) (hf.mono hsub)
        ⟨C, by
          rintro _ ⟨t, ht, rfl⟩
          exact hC t (ball_subset_ball hDeltaLeEpsilon ht.1) ht.2⟩
    refine (hd.differentiableAt (ball_mem_nhds s hDeltaPos2)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds s hDeltaPos2] with t ht
    by_cases htSpec : t = s
    · subst htSpec
      simp [hsS]
    · rw [Function.update_of_ne htSpec]
      simp [hiso t (ball_subset_ball hDeltaEps ht) htSpec]
  · set δ := min ε δ₀ with hδ
    have hDeltaPos2 : 0 < δ := lt_min hε hδ₀
    have hnot : ∀ t ∈ ball s δ, t ∉ S := fun t ht => by
      by_cases htSpec : t = s
      · rwa [htSpec]
      · exact hiso t (ball_subset_ball (min_le_left _ _) ht) htSpec
    have hsub : ball s δ ⊆ ball 0 r \ S := fun t ht =>
      ⟨(ball_subset_ball (min_le_right _ _)).trans hBallSubset6 ht, hnot t ht⟩
    refine ((hf.mono hsub).differentiableAt (ball_mem_nhds s hDeltaPos2)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds s hDeltaPos2] with t ht
    simp [hnot t ht]

theorem countable_discrete_ball_inter {r : ℝ} {S : Set ℂ}
    (hS : ∀ s ∈ ball (0 : ℂ) r, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S) :
    (ball (0 : ℂ) r ∩ S).Countable := by
  have hdisc : DiscreteTopology ↥(ball (0 : ℂ) r ∩ S) := by
    rw [discreteTopology_subtype_iff]
    intro s hs
    obtain ⟨ε, hε, hiso⟩ := hS s hs.1
    rw [← disjoint_iff, disjoint_principal_right]
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds s hε), self_mem_nhdsWithin] with t ht htSpec
    exact fun htS => hiso t ht.2 htSpec htS.2
  have : Countable ↥(ball (0 : ℂ) r ∩ S) :=
    TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact Set.to_countable _

theorem isolated_zeros_of_nonvanishing_near_zero {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r \ {0}))
    (h0 : ∃ ε > 0, ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → h t ≠ 0) :
    ∀ s ∈ ball (0 : ℂ) r, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → h t ≠ 0 := by
  obtain ⟨ε₀, hε₀, hNonzero⟩ := h0
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0
    exact ⟨ε₀, hε₀, fun t ht htSpec => hNonzero t htSpec (by simpa using ht)⟩
  have hU : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have han : AnalyticOnNhd ℂ h (ball 0 r \ {0}) := hh.analyticOnNhd hU
  have hsU : s ∈ ball (0 : ℂ) r \ {0} := ⟨hs, hs0⟩
  rcases (han s hsU).eventually_eq_zero_or_eventually_ne_zero with hz | hnz
  · exfalso
    have imported_bound_spec := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_punctured_ball2 r) hsU hz
    set ρ := min ε₀ r / 2 with hρ
    have hRhoPos2 : 0 < ρ := half_pos (lt_min hε₀ hr)
    have hRhoLt2 : ρ < min ε₀ r := half_lt_self (lt_min hε₀ hr)
    have hRhoPos : (ρ : ℂ) ≠ 0 := by exact_mod_cast hRhoPos2.ne'
    have hRhoBound3 : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hRhoPos2.le]
    refine hNonzero ρ hRhoPos (by rw [hRhoBound3]; exact hRhoLt2.trans_le (min_le_left _ _)) (imported_bound_spec ⟨?_, hRhoPos⟩)
    rw [mem_ball, dist_zero_right, hRhoBound3]
    exact hRhoLt2.trans_le (min_le_right _ _)
  · obtain ⟨U, hU, hUSub⟩ := Filter.eventually_iff_exists_mem.1 hnz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hU
    exact ⟨ε, hε, fun t ht htSpec => hUSub t (hball ⟨ht, htSpec⟩)⟩

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.ComplexBranchDifferentialBound.DiskSingularities
