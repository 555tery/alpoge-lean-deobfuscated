/- Reading edition
Constructs a nonvanishing holomorphic representative on each smaller disc using local
continuous representatives in a set closed under nonzero complex scaling.
-/

import P.Hyperbolicity.L.LogConeMetricsAndExtremalDisks

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2.Log2.HolomorphicDiscZeroRemoval

variable {M : ℕ}

theorem mem_of_proportional_ne_zero {S : Set (ComplexVec M)} (hS0 : (0 : ComplexVec M) ∉ S)
    (hSmulMem12 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {u v : ComplexVec M} (hu : u ∈ S) (hWitness : v ≠ 0)
    (huv : ∀ i j, u i * v j = u j * v i) : v ∈ S := by
  have hu0 : u ≠ 0 := fun h => hS0 (h ▸ hu)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hNoNonzero
    exact hu0 (funext fun i => not_not.1 fun h => hNoNonzero ⟨i, h⟩)
  have hvNe11 : v i ≠ 0 := by
    intro hvNe11
    apply hWitness
    funext j
    have h := huv i j
    rw [hvNe11, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hi
  have heq : v = (v i / u i) • u := by
    funext j
    have h := huv i j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h
  rw [heq]
  exact hSmulMem12 u hu _ (div_ne_zero hvNe11 hi)

theorem exists_nonvanishing_disc_lift {S : Set (ComplexVec M)} (hS0 : (0 : ComplexVec M) ∉ S)
    (hSmulMem12 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {F : ℂ → ComplexVec M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hFMem14 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S)
    (hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → ComplexVec M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i) (h0 : F 0 ≠ 0)
    {r : ℝ} (hr1 : r < 1) :
    ∃ G : ℂ → ComplexVec M, DifferentiableOn ℂ G (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, G z ∈ S) ∧
      ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G z = c • F z := by
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hnz : ∀ u ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] u, F z ≠ 0 := by
    intro u hu
    refine (hFa u hu).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hEventually55 => h0 ?_
    exact hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hu hEventually55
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
  have hLocalMax : ∀ z ∈ ball (0 : ℂ) r,
      ∀ᶠ z' in 𝓝[≠] z, F z' = P z' • g z' ∧ F z' ≠ 0 ∧ F z' ∈ insert 0 S := by
    intro z hz
    have hzClosed3 := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin.1 hgEq5) z hzClosed3
    rw [disjoint_principal_right] at h1
    have h2 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ ball (0 : ℂ) r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [h1, h2, hnz z (hsub hzClosed3)] with z' hNotMem54 h2' hTLe
    refine ⟨?_, hTLe, hFMem14 z' (hsub (ball_subset_closedBall h2'))⟩
    by_contra hNonzero
    exact hNotMem54 ⟨ball_subset_closedBall h2', hNonzero⟩
  refine ⟨g, fun z hz =>
    (hga z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro z hz
    have hzClosed3 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨E, hComponent, hES, hValueSpec2⟩ := hloc z (hsub hzClosed3)
    have hgCont3 : ContinuousAt g z := (hga z hzClosed3).continuousAt
    have hEventually55 : ∀ i j, ∀ᶠ z' in 𝓝[≠] z, E z' i * g z' j - E z' j * g z' i = 0 := by
      intro i j
      filter_upwards [hLocalMax z hz, nhdsWithin_le_nhds hValueSpec2] with z' hz' hrel
      obtain ⟨he, hNonzero, -⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => hNonzero (by rw [he, hP, zero_smul])
      have h1 := hrel i j
      rw [he] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : P z' * (E z' i * g z' j - E z' j * g z' i) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left hP
    refine mem_of_proportional_ne_zero hS0 hSmulMem12 hES (hgne ⟨z, hzClosed3⟩) fun i j => ?_
    have hc : ContinuousAt (fun z' => E z' i * g z' j - E z' j * g z' i) z := by
      have hEIndep : ContinuousAt (fun z' => E z' i) z := (continuous_apply i).continuousAt.comp hComponent
      have hCoeffEq4 : ContinuousAt (fun z' => E z' j) z := (continuous_apply j).continuousAt.comp hComponent
      have hgi : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp hgCont3
      have hGMul : ContinuousAt (fun z' => g z' j) z := (continuous_apply j).continuousAt.comp hgCont3
      exact (hEIndep.mul hGMul).sub (hCoeffEq4.mul hgi)
    have hT : Tendsto (fun z' => E z' i * g z' j - E z' j * g z' i) (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm (hEventually55 i j))
    have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hT
    exact sub_eq_zero.1 this
  · intro z hz hFAux4
    have hzClosed3 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨i, hi⟩ : ∃ i, g z i ≠ 0 := by
      by_contra hNoNonzero
      exact hgne ⟨z, hzClosed3⟩ (funext fun i => not_not.1 fun h => hNoNonzero ⟨i, h⟩)
    have hgCont3 : ContinuousAt g z := (hga z hzClosed3).continuousAt
    have hFc : ContinuousAt F z := (hFa z (hsub hzClosed3)).continuousAt
    have hgCont : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp hgCont3
    have hFCont : ContinuousAt (fun z' => F z' i) z := (continuous_apply i).continuousAt.comp hFc
    have hgi : ∀ᶠ z' in 𝓝[≠] z, g z' i ≠ 0 := nhdsWithin_le_nhds (hgCont.eventually_ne hi)
    set μ : ℂ := F z i / g z i with hMuDef
    have hT : Tendsto (fun z' => (F z' i / g z' i) • g z') (𝓝[≠] z) (𝓝 (μ • g z)) :=
      ((hFCont.div hgCont hi).smul hgCont3).tendsto.mono_left nhdsWithin_le_nhds
    have hT' : Tendsto F (𝓝[≠] z) (𝓝 (μ • g z)) := by
      refine Tendsto.congr' ?_ hT
      filter_upwards [hLocalMax z hz, hgi] with z' hz' hgAux8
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

end ArithmeticCore.Hyperbolic2.Log2.HolomorphicDiscZeroRemoval
