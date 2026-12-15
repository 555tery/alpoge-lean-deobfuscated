/- Reading edition
Constructs a holomorphic map into a punctured cone on each smaller disk that agrees
projectively with the original map wherever it is nonzero.
-/

import P.Hyperbolicity.P.ProjectiveDiscChainSeparation

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2.ConeDiskZeroRemoval

variable {N M : ℕ}

theorem exists_rescaled_disc_in_set {S : Set (ComplexVec M)} (hS : IsPuncturedClosedCone S) {F : ℂ → ComplexVec M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hMapsTo17 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S) (h0 : F 0 ≠ 0)
    {r : ℝ} (hr1 : r < 1) :
    ∃ G : ℂ → ComplexVec M, DifferentiableOn ℂ G (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, G z ∈ S) ∧
      ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G z = c • F z := by
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hnz : ∀ u ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] u, F z ≠ 0 := by
    intro u hu
    refine (hFa u hu).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hEventually48 => h0 ?_
    exact hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hu hEventually48
      (mem_ball_self one_pos)
  have hMeromorphic : MeromorphicOn F (closedBall 0 r) := fun z hz => (hFa z (hsub hz)).meromorphicAt
  have htop : ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt F u ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨z, hz⟩ := (htop.and (hnz u (hsub u.2))).exists
    exact hz.2 hz.1
  obtain ⟨g, hga, hgne, hgEq5⟩ := hMeromorphic.extract_zeros_poles htop
    ((MeromorphicOn.divisor F (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))
  set P : ℂ → ℂ := ∏ᶠ u, (fun x => x - u) ^ MeromorphicOn.divisor F (closedBall (0 : ℂ) r) u
  have hloc : ∀ z ∈ ball (0 : ℂ) r,
      ∀ᶠ z' in 𝓝[≠] z, F z' = P z' • g z' ∧ F z' ≠ 0 ∧ F z' ∈ insert 0 S := by
    intro z hz
    have hzClosed := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin.1 hgEq5) z hzClosed
    rw [disjoint_principal_right] at h1
    have h2 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ ball (0 : ℂ) r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [h1, h2, hnz z (hsub hzClosed)] with z' hNotMem54 h2' hTLe
    refine ⟨?_, hTLe, hMapsTo17 z' (hsub (ball_subset_closedBall h2'))⟩
    by_contra hNonzero
    exact hNotMem54 ⟨ball_subset_closedBall h2', hNonzero⟩
  refine ⟨g, fun z hz =>
    (hga z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro z hz
    have hEventually48 : ∀ᶠ z' in 𝓝[≠] z, g z' ∈ insert 0 S := by
      filter_upwards [hloc z hz] with z' hz'
      obtain ⟨he, hNonzero, hBounds2⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => hNonzero (by rw [he, hP, zero_smul])
      have := hS.2.2 _ (hBounds2.resolve_left hNonzero) (P z')⁻¹ (inv_ne_zero hP)
      rw [he, smul_smul, inv_mul_cancel₀ hP, one_smul] at this
      exact Or.inr this
    have hClosed4 : g z ∈ insert 0 S := hS.2.1.mem_of_tendsto
      ((hga z (ball_subset_closedBall hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hEventually48
    exact hClosed4.resolve_left (hgne ⟨z, ball_subset_closedBall hz⟩)
  · intro z hz hFAux4
    have hzClosed : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨i, hi⟩ : ∃ i, g z i ≠ 0 := by
      by_contra hAllZero4
      exact hgne ⟨z, hzClosed⟩ (funext fun i => not_not.1 fun h => hAllZero4 ⟨i, h⟩)
    have hSign5 : ContinuousAt g z := (hga z hzClosed).continuousAt
    have hFc : ContinuousAt F z := (hFa z (hsub hzClosed)).continuousAt
    have hgCont : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp hSign5
    have hFCont : ContinuousAt (fun z' => F z' i) z := (continuous_apply i).continuousAt.comp hFc
    have hgi : ∀ᶠ z' in 𝓝[≠] z, g z' i ≠ 0 := nhdsWithin_le_nhds (hgCont.eventually_ne hi)
    set μ : ℂ := F z i / g z i with hMuDef
    have hT : Tendsto (fun z' => (F z' i / g z' i) • g z') (𝓝[≠] z) (𝓝 (μ • g z)) :=
      ((hFCont.div hgCont hi).smul hSign5).tendsto.mono_left nhdsWithin_le_nhds
    have hT' : Tendsto F (𝓝[≠] z) (𝓝 (μ • g z)) := by
      refine Tendsto.congr' ?_ hT
      filter_upwards [hloc z hz, hgi] with z' hz' hgAux8
      have he := hz'.1
      have h1 : F z' i = P z' * g z' i := by rw [he]; rfl
      show (F z' i / g z' i) • g z' = F z'
      rw [h1, mul_div_assoc, div_self hgAux8, mul_one, he]
    have hFEq2 : F z = μ • g z :=
      tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT'
    have hμ : μ ≠ 0 := by
      intro hμ
      apply hFAux4
      rw [hFEq2, hμ, zero_smul]
    exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [hFEq2, smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩

end ArithmeticCore.Hyperbolic2.ConeDiskZeroRemoval
