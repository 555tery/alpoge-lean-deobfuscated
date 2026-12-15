/- Reading edition
Constructs a linear projection with Zariski dense image and norm control, then obtains a
monic coordinate equation with sufficiently many distinct roots in generic fibres.
-/

import P.AdditionalResults.M.MonicEquationWithGenericFibreCount
import P.AdditionalResults.N.NormControllingLinearProjections
import P.AdditionalResults.C.CoordinateEquationsWithSimpleRoots
import P.AdditionalResults.S.SimpleRootsAndHomogeneousConeRelations

namespace HeightConstants

open MvPolynomial Module Filter Topology

theorem exists_norm_controlling_free_projection {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ} (hNonzero : T.Nonempty)
    (chart2 : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧ (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧ P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ (u : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)) (C : ℝ), (∀ p ∈ T, ‖p ∘ some‖ ≤ C * ‖u (p ∘ some)‖) ∧
      ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (u (p ∘ some)) q = 0) → q = 0 := by
  classical
  let π : (Option κ → ℂ) →ₗ[ℂ] (κ → ℂ) := LinearMap.funLeft ℂ ℂ some
  obtain ⟨p₀, hp₀⟩ := hNonzero
  obtain ⟨φ₀, e₀, hChartAnalytic2, -, mem₀, hThetaTangentZero⟩ := chart2 p₀ hp₀
  obtain ⟨u, C', inj, prop⟩ := exists_injective_projection_with_norm_bound (T := π '' T) (A := π ∘ₗ (fderiv ℂ φ₀ e₀).toLinearMap) hτ
    ((injective_iff_map_eq_zero _).2 hThetaTangentZero) (r := r) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := dep (L ∘ₗ π)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  let w := u ∘ₗ π
  have free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (w p) q = 0) → q = 0 := fun q hq => by
    obtain ⟨s, h₁, h₂, h₃⟩ := exists_differentiable_local_right_inverse w hτ hChartAnalytic2 ((injective_iff_map_eq_zero _).1 inj)
    have h₄ : ∀ᶠ x in 𝓝 (w (φ₀ e₀)), φ₀ (s x) ∈ T := h₁.continuousAt.eventually (h₂.symm ▸ mem₀)
    refine MvPolynomial.funext fun x => ?_
    refine (AnalyticOnNhd.eval_mvPolynomial q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (z₀ := w (φ₀ e₀)) trivial ?_ trivial
    filter_upwards [h₃, h₄] with z a b
    simpa [a] using hq _ b
  exact ⟨u, C', fun p hp => prop _ ⟨p, hp, rfl⟩, free⟩

theorem exists_monic_with_full_generic_fibres {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ} {C C' : ℝ}
    (chart2 : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧ (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    {γ : Type} [Fintype γ] [Nonempty γ] {o : γ → Option κ} (hf : ∀ c, ∃ p ∈ T, p (o c) ≠ 0)
    (closed : ∀ p ∈ closure T, (∀ c, p (o c) ≠ 0) → p ∈ T) (bound : ∀ p ∈ T, ‖p none‖ ≤ C * ‖p ∘ some‖)
    (identity : ∀ G : MvPolynomial (Option κ) ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T, eval q G = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧ P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0)
    {u : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} (prop : ∀ p ∈ T, ‖p ∘ some‖ ≤ C' * ‖u (p ∘ some)‖)
    (free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (u (p ∘ some)) q = 0) → q = 0) :
    ∃ (Q : Polynomial (MvPolynomial τ ℂ)) (D : MvPolynomial τ ℂ), Q.Monic ∧ Q.natDegree ≤ r ∧ D ≠ 0 ∧
      (∀ p ∈ T, Q.eval₂ (eval (u (p ∘ some))) (p none) = 0) ∧ ∀ x, eval x D ≠ 0 → ∃ s : Finset ℂ,
        s.card = Q.natDegree ∧ ∀ v ∈ s, ∃ p ∈ T, u (p ∘ some) = x ∧ p none = v := by
  classical
  let w := u ∘ₗ LinearMap.funLeft ℂ ℂ some
  have hWContinuous : Continuous w := w.continuous_of_finiteDimensional
  choose Δ R hDeltaNe14 hRDeg2 rR hRSpec18 using fun c => exists_generically_separable_coord_relations w (fun G H h => by
    refine or_iff_not_imp_left.2 fun hG => ?_
    push Not at hG
    obtain ⟨p, hp, hG⟩ := hG
    refine identity H p hp ?_
    filter_upwards [((MvPolynomial.continuous_eval G).continuousAt.eventually_ne hG).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with q a b
    simpa [a] using h q b) free dep (hf c)
  obtain ⟨D, P, D_one_pos, deg, root, simple⟩ : ∃ (D : MvPolynomial τ ℂ) (P : Option κ → Polynomial (MvPolynomial τ ℂ)),
      D ≠ 0 ∧ (∀ i, (P i).natDegree ≤ r) ∧ (∀ p ∈ T, ∀ i, (P i).eval₂ (eval (w p)) (p i) = 0) ∧
      ∀ p ∈ closure T, eval (w p) D ≠ 0 → (∀ c, p (o c) ≠ 0) ∧ ∀ i, (P i).derivative.eval₂ (eval (w p)) (p i) ≠ 0 := by
    refine ⟨∏ c, Δ c, R (Classical.arbitrary γ), Finset.prod_ne_zero_iff.2 fun c _ => hDeltaNe14 c, hRDeg2 _, rR _,
      fun p hp h => ?_⟩
    rw [map_prod, Finset.prod_ne_zero_iff] at h
    exact ⟨fun c => (hRSpec18 c p hp (h c (Finset.mem_univ _))).1, (hRSpec18 _ p hp (h _ (Finset.mem_univ _))).2⟩
  obtain ⟨p₁, hp₁, hD⟩ : ∃ p ∈ T, eval (w p) D ≠ 0 := by
    by_contra h
    push Not at h
    exact D_one_pos (free D h)
  let Ψ : (Option κ → ℂ) → (τ → ℂ) × ℂ := fun p => (w p, p none)
  have hPsiContinuous : Continuous Ψ := hWContinuous.prodMk (continuous_apply none)
  have b₁ : ∀ p ∈ T, ‖p ∘ some‖ ≤ |C'| * ‖w p‖ := fun p hp =>
    (prop p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨Q, mon, totalCost, hQ, all⟩ := exists_monic_of_simple_fibres (Z := Ψ '' T) (D := D) (P := P none) (C := |C| * |C'|)
    (by rintro _ ⟨p, hp, rfl⟩; exact root p hp none)
    (by rintro _ ⟨p, hp, rfl⟩ h; exact (simple p (subset_closure hp) h).2 none)
    (by
      rintro _ ⟨p, hp, rfl⟩ h
      obtain ⟨φ, e, hChartAnalytic, rfl, mem, hThetaTangentZero2⟩ := chart2 p hp
      obtain ⟨s, h₁, h₂, h₃⟩ := exists_differentiable_local_right_inverse w hτ hChartAnalytic fun v hWitness => hThetaTangentZero2 v (funext fun i =>
        fderiv_coord_eq_zero_of_simple_root w hChartAnalytic (mem.mono fun x hx => root _ hx (some i))
          ((simple _ (subset_closure hp) h).2 _) hWitness)
      refine ⟨fun x => φ (s x) none, ?_, by simp only [Ψ, h₂], ?_⟩
      · exact differentiableAt_pi.1 ((h₂.symm ▸ hChartAnalytic.differentiableAt).comp _ h₁) none
      · filter_upwards [h₃, h₁.continuousAt.eventually (h₂.symm ▸ mem)] with x a b
        exact ⟨_, b, Prod.ext a rfl⟩)
    (fun z hz h => by
      have cp : IsCompact (Ψ '' (closure T ∩ Metric.closedBall 0 ((|C'| + 1) * (‖z‖ + 1)))) :=
        ((isCompact_closedBall _ _).inter_left isClosed_closure).image hPsiContinuous
      have hz' : z ∈ closure (Metric.ball 0 (‖z‖ + 1) ∩ Ψ '' T) :=
        Metric.isOpen_ball.inter_closure ⟨by simp, hz⟩
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := cp.isClosed.closure_subset_iff.2 (by
        rintro _ ⟨hb, p, hp, rfl⟩
        rw [mem_ball_zero_iff] at hb
        have n₁ : ‖w p‖ ≤ ‖z‖ + 1 := (norm_fst_le (Ψ p)).trans hb.le
        have n₂ : ‖p none‖ ≤ ‖z‖ + 1 := (norm_snd_le (Ψ p)).trans hb.le
        have n₃ := mul_le_mul_of_nonneg_left n₁ (abs_nonneg C')
        have n₄ : 0 ≤ |C'| * (‖z‖ + 1) := by positivity
        refine ⟨p, ⟨subset_closure hp, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 ?_)⟩, rfl⟩
        rintro (_ | i)
        · linarith
        · linarith [norm_le_pi_norm (p ∘ some) i, b₁ p hp, norm_nonneg z, show ‖p (some i)‖ = ‖(p ∘ some) i‖ from rfl]) hz'
      exact ⟨p, closed p hp (simple p hp h).1, rfl⟩)
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [mul_assoc]
      exact (bound p hp).trans (mul_le_mul (le_abs_self _) (b₁ p hp) (norm_nonneg _) (abs_nonneg _))) hD
  let l : τ → MvPolynomial (Option κ) ℂ := fun j => ∑ i, MvPolynomial.C (w (Pi.single i 1) j) * X i
  have hl : ∀ p j, eval p (l j) = w p j := fun p j => by
    conv_rhs => rw [pi_eq_sum_univ' p, map_sum]
    simp [l, mul_comm]
  have hG : ∀ p, eval p (Q.eval₂ (aeval l).toRingHom (X none)) = Q.eval₂ (eval (w p)) (p none) := fun p => by
    rw [Polynomial.hom_eval₂, eval_X]
    congr 1
    exact ringHom_ext (fun c => by simp) fun j => by simp [hl]
  refine ⟨Q, D, mon, totalCost.trans (deg none), D_one_pos, fun p hp => (hG p).symm.trans ?_, fun x hx => (all x hx).imp
    fun s hs => ⟨hs.1, fun v hWitness => (hs.2 v hWitness).imp fun p hp => ⟨hp.1, Prod.ext_iff.1 hp.2⟩⟩⟩
  refine identity _ p₁ hp₁ ?_ p hp
  filter_upwards [(hWContinuous.continuousAt.eventually hQ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q a b
  rw [hG]
  exact a _ ⟨q, b, rfl⟩

end HeightConstants
