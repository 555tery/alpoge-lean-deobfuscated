/- Reading edition
Derives locally uniform subsequence convergence to holomorphic limits for scalar and
finite-dimensional complex maps that are eventually holomorphic and uniformly bounded near
each point.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.HolomorphicSubsequenceCompactness2

private lemma locally_uniform_subseq {α : Type} [TopologicalSpace α] {F : ℕ → α → ℂ}
    {f : α → ℂ} {s : Set α} (h : TendstoLocallyUniformlyOn F f atTop s) {τ : ℕ → ℕ}
    (hτ : StrictMono τ) : TendstoLocallyUniformlyOn (fun k => F (τ k)) f atTop s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  obtain ⟨t, ht, hEventuallyEq12⟩ := h ε hε x hx
  exact ⟨t, ht, hτ.tendsto_atTop.eventually hEventuallyEq12⟩

private def toComplexVec (z : ℂ) : ComplexVec 1 := fun _ => z

private lemma continuous_to_space_one : Continuous toComplexVec := continuous_pi fun _ => continuous_id

private lemma differentiable_to_space_one : Differentiable ℂ toComplexVec :=
  differentiable_pi.2 fun _ => differentiable_id

private lemma norm_sub_eq_norm_coord_zero (w w' : ComplexVec 1) : ‖w' - w‖ = ‖w' 0 - w 0‖ := by
  have : ∀ v : ComplexVec 1, ‖v‖ = ‖v 0‖ := fun v => by
    simp [Pi.norm_def]
  simpa using this (w' - w)

theorem exists_holomorphic_subseq_scalar (hH : holomorphicMeanValueAndMontel) {Ω : Set ℂ} (hOpen21 : IsOpen Ω)
    (G : ℕ → ℂ → ℂ)
    (hG : ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball y s) ∧
      ∀ z ∈ ball y s, ‖G k z‖ ≤ b) :
    ∃ (L : ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ L Ω ∧
      TendstoLocallyUniformlyOn (fun k => G (σ k)) L atTop Ω := by
  set p : ComplexVec 1 → ℂ := fun w => w 0
  have hpc : Continuous p := continuous_apply 0
  have hpd : Differentiable ℂ p := differentiable_apply 0
  have hPreOpen : IsOpen (p ⁻¹' Ω) := hOpen21.preimage hpc
  have hball : ∀ (w : ComplexVec 1) (s : ℝ), MapsTo p (ball w s) (ball (w 0) s) := by
    intro w s w' hw'
    simp only [mem_ball, dist_eq_norm] at hw' ⊢
    rwa [norm_sub_eq_norm_coord_zero w w'] at hw'
  obtain ⟨g, σ, hσ, hgd, hgt⟩ := (hH 1 (p ⁻¹' Ω) hPreOpen).2 (fun k w => G k (w 0)) (by
    intro w hw
    obtain ⟨s, hs, b, hEventuallyEq12⟩ := hG (w 0) hw
    refine ⟨s, hs, b, hEventuallyEq12.mono fun k hk => ⟨?_, fun z hz => hk.2 _ (hball w s hz)⟩⟩
    exact hk.1.comp hpd.differentiableOn (hball w s))
  have hmaps : MapsTo toComplexVec Ω (p ⁻¹' Ω) := fun z hz => hz
  refine ⟨g ∘ toComplexVec, σ, hσ, hgd.comp differentiable_to_space_one.differentiableOn hmaps, ?_⟩
  exact hgt.comp toComplexVec hmaps continuous_to_space_one.continuousOn

theorem exists_holomorphic_subseq_vector (hH : holomorphicMeanValueAndMontel) {N : ℕ} {Ω : Set ℂ} (hOpen21 : IsOpen Ω)
    (G : ℕ → ℂ → ComplexVec N)
    (hG : ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball y s) ∧
      ∀ z ∈ ball y s, ‖G k z‖ ≤ b) :
    ∃ (L : ℂ → ComplexVec N) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ L Ω ∧
      TendstoLocallyUniformlyOn (fun k => G (σ k)) L atTop Ω := by
  have key : ∀ T : Finset (Fin N), ∃ (L : ℂ → ComplexVec N) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ i ∈ T,
      DifferentiableOn ℂ (fun z => L z i) Ω ∧
        TendstoLocallyUniformlyOn (fun k z => G (σ k) z i) (fun z => L z i) atTop Ω := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, id, strictMono_id, by simp⟩
    | @insert a T ha ih =>
      obtain ⟨L, σ, hσ, hL⟩ := ih
      obtain ⟨L', τ, hτ, hTauSpec, hTauSpec9⟩ := exists_holomorphic_subseq_scalar hH hOpen21
        (fun k z => G (σ k) z a) (by
          intro y hy
          obtain ⟨s, hs, b, hEventuallyEq12⟩ := hG y hy
          refine ⟨s, hs, b, (hσ.tendsto_atTop.eventually hEventuallyEq12).mono fun k hk => ⟨?_, fun z hz => ?_⟩⟩
          · exact differentiableOn_pi.1 hk.1 a
          · exact (norm_le_pi_norm (G (σ k) z) a).trans (hk.2 z hz))
      refine ⟨fun z => Function.update (L z) a (L' z), σ ∘ τ, hσ.comp hτ, ?_⟩
      intro i hi
      by_cases hia : i = a
      · subst hia
        simp only [Function.update_self]
        exact ⟨hTauSpec, hTauSpec9⟩
      · have hiT : i ∈ T := by
          rcases Finset.mem_insert.1 hi with h | h
          · exact absurd h hia
          · exact h
        simp only [Function.update_of_ne hia]
        exact ⟨(hL i hiT).1, locally_uniform_subseq (hL i hiT).2 hτ⟩
  obtain ⟨L, σ, hσ, hL⟩ := key Finset.univ
  refine ⟨L, σ, hσ, differentiableOn_pi.2 fun i => (hL i (Finset.mem_univ i)).1, ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hi : ∀ i : Fin N, ∃ t ∈ 𝓝[Ω] x, ∀ᶠ n in atTop, ∀ y ∈ t, dist (L y i) (G (σ n) y i) < ε :=
    fun i => Metric.tendstoLocallyUniformlyOn_iff.1 (hL i (Finset.mem_univ i)).2 ε hε x hx
  choose t ht hEventuallyEq12 using hi
  refine ⟨⋂ i, t i, Filter.iInter_mem.2 ht, ?_⟩
  filter_upwards [Filter.eventually_all.2 hEventuallyEq12] with n hn y hy
  rw [dist_pi_lt_iff hε]
  exact fun i => hn i y (mem_iInter.1 hy i)

end ArithmeticCore.Hyperbolic2.HolomorphicSubsequenceCompactness2
