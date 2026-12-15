/- Reading edition
Shows that a pointwise proportional correspondence between two lattice-periodic projective
embeddings lifts locally analytically with constant derivative, yielding a global linear
isomorphism carrying one lattice onto the other.
-/

import P.Periods.A.AnalyticCoordinatesOnClosedCones

namespace PeriodLatticeRealization

open Transcendence.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem IsProjectiveLatticeEmbedding.analyticAt2 (h : IsProjectiveLatticeEmbedding f Λ) (z : Fin g → ℂ) : AnalyticAt ℂ f z :=
  analyticOnNhd_of_differentiableOn2 isOpen_univ h.differentiable.differentiableOn z trivial

omit [Fintype ι] in
private theorem IsProjectiveLatticeEmbedding.scalar_ne_zero2 (h : IsProjectiveLatticeEmbedding f Λ) {z : Fin g → ℂ} {a : ℂ} {x : ι → ℂ} (e : f z = a • x) :
    a ≠ 0 := fun o => h.ne_zero z (by rw [e, o, zero_smul])

theorem IsProjectiveLatticeEmbedding.proportional_of_eventually_proportional (h : IsProjectiveLatticeEmbedding f Λ) (h' : IsProjectiveLatticeEmbedding f' Λ') {w : Fin g → ℂ}
    (k : ∀ᶠ z in 𝓝 w, ∃ z', ∃ a : ℂ, f z = a • f' z') (z : Fin g → ℂ) : ∃ z', ∃ a : ℂ, f z = a • f' z' := by
  set S : Set (Fin g → ℂ) := {z | ∃ z', ∃ a : ℂ, f z = a • f' z'}
  have hS : IsClosed S := h'.isClosed_proportional_image.preimage h.differentiable.continuous
  have hc : IsClosed (interior S) := by
    refine isClosed_of_closure_subset fun u hu => ?_
    obtain ⟨u', c, e⟩ := closure_minimal interior_subset hS hu
    obtain ⟨p, q, ap, mem_adjoin, -, hx⟩ := h'.exists_local_analytic_inverse2 u' (h.scalar_ne_zero2 e)
    rw [← e] at ap mem_adjoin hx
    have A_le_next_scale : AnalyticAt ℂ (fun z => f z - q (f z) • f' (p (f z))) u :=
      (h.analyticAt2 u).sub ((mem_adjoin.comp (h.analyticAt2 u)).smul ((h'.analyticAt2 _).comp (ap.comp (h.analyticAt2 u))))
    obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1
      (A_le_next_scale.eventually_analyticAt.and ((h.analyticAt2 u).continuousAt.eventually hx))
    obtain ⟨v, hWitness, hv'⟩ := mem_closure_iff.1 hu _ Metric.isOpen_ball (Metric.mem_ball_self r₀)
    have z₀ := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun y hy => (hr y hy).1)
      (convex_ball u r).isPreconnected hWitness (by
        filter_upwards [mem_interior_iff_mem_nhds.1 hv', Metric.isOpen_ball.mem_nhds hWitness] with y y₁ y₂
        exact sub_eq_zero.2 ((hr y y₂).2 y₁))
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [Metric.ball_mem_nhds u r₀] with y hy
    exact ⟨_, _, sub_eq_zero.1 (z₀ hy)⟩
  have hu := IsClopen.eq_univ ⟨hc, isOpen_interior⟩ ⟨w, mem_interior_iff_mem_nhds.2 k⟩
  exact interior_subset (s := S) (hu ▸ Set.mem_univ z)

private theorem IsProjectiveLatticeEmbedding.eventually_eq_zero_of_mem_lattice (h : IsProjectiveLatticeEmbedding f Λ) : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero 0)
  let π : (ι → ℂ) →L[ℂ] ι → ℂ :=
    f 0 j • ContinuousLinearMap.id ℂ _ - (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).smulRight (f 0)
  have hπ : ∀ x, π x = f 0 j • x - x j • f 0 := fun x => rfl
  have d := π.hasFDerivAt.comp 0 (h.differentiable 0).hasFDerivAt
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith (π.comp (fderiv ℂ f 0)).toLinearMap
    (LinearMap.ker_eq_bot'.2 fun t ht => h.hNondegenerate16 0 t ((f 0 j)⁻¹ * fderiv ℂ f 0 t j) (by
      have e : f 0 j • fderiv ℂ f 0 t = fderiv ℂ f 0 t j • f 0 := sub_eq_zero.1 ht
      rw [mul_smul, ← e, inv_smul_smul₀ hj]))
  filter_upwards [eventually_nhdsWithin_iff.1 (d.eventually_ne (c := 0) ⟨C, hC⟩)] with v hWitness m
  by_contra o
  obtain ⟨c, e⟩ := (h.fibre v 0).2 (by simpa using m)
  exact hWitness o (by simp [hπ, e, smul_smul, mul_comm])

omit [Fintype ι] in
private theorem IsProjectiveLatticeEmbedding.sub_mem_iff_proportional (h : IsProjectiveLatticeEmbedding f Λ) (h' : IsProjectiveLatticeEmbedding f' Λ') {z u v : Fin g → ℂ}
    (e : ∃ a : ℂ, f z = a • f' u) : u - v ∈ Λ' ↔ ∃ a : ℂ, f z = a • f' v := by
  obtain ⟨a, e⟩ := e
  rw [← h'.fibre]
  exact ⟨fun ⟨c, k⟩ => ⟨a * c, by rw [e, k, mul_smul]⟩,
    fun ⟨c, k⟩ => ⟨a⁻¹ * c, by rw [mul_smul, ← k, e, inv_smul_smul₀ (h.scalar_ne_zero2 e)]⟩⟩

omit [Fintype ι] in
private theorem IsProjectiveLatticeEmbedding.sub_mem_of_proportional (h : IsProjectiveLatticeEmbedding f Λ) {z w : Fin g → ℂ} {x : ι → ℂ} (e : ∃ a : ℂ, f z = a • x)
    (e' : ∃ a : ℂ, f w = a • x) : z - w ∈ Λ := by
  obtain ⟨a, e⟩ := e
  obtain ⟨c, e'⟩ := e'
  exact (h.fibre z w).1 ⟨a * c⁻¹, by rw [mul_smul, e', inv_smul_smul₀ (h.scalar_ne_zero2 e'), e]⟩

private theorem IsProjectiveLatticeEmbedding.exists_local_analytic_lift (h : IsProjectiveLatticeEmbedding f Λ) (h' : IsProjectiveLatticeEmbedding f' Λ') (k : ∀ z, ∃ z', ∃ a : ℂ, f z = a • f' z')
    (w : Fin g → ℂ) : ∃ P, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, ∃ a : ℂ, f z = a • f' (P z) := by
  obtain ⟨w', c, e⟩ := k w
  obtain ⟨p, q, ap, -, -, hx⟩ := h'.exists_local_analytic_inverse2 w' (h.scalar_ne_zero2 e)
  rw [← e] at ap hx
  exact ⟨p ∘ f, ap.comp (h.analyticAt2 w),
    ((h.analyticAt2 w).continuousAt.eventually hx).mono fun z hz => ⟨_, hz (k z)⟩⟩

private theorem IsProjectiveLatticeEmbedding.fderiv_eq_of_local_lifts (h : IsProjectiveLatticeEmbedding f Λ) (h' : IsProjectiveLatticeEmbedding f' Λ') {P Q : (Fin g → ℂ) → Fin g → ℂ}
    {w : Fin g → ℂ} (hContP : ContinuousAt P w) (hContQ2 : ContinuousAt Q w)
    (hP : ∀ᶠ z in 𝓝 w, ∃ a : ℂ, f z = a • f' (P z)) (hQ : ∀ᶠ z in 𝓝 w, ∃ a : ℂ, f z = a • f' (Q z)) :
    fderiv ℂ P w = fderiv ℂ Q w := by
  have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ' := (hP.and hQ).mono fun z hz => (h.sub_mem_iff_proportional h' hz.1).2 hz.2
  have t : Tendsto (fun z => P z - Q z - (P w - Q w)) (𝓝 w) (𝓝 0) := by
    exact tendsto_sub_nhds_zero_iff.2 (hContP.sub hContQ2).tendsto
  rw [← fderiv_add_const (f := Q) (P w - Q w)]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [m, t.eventually h'.eventually_eq_zero_of_mem_lattice] with z z₁ z₂
  rw [← sub_eq_zero.1 (z₂ (Λ'.sub_mem z₁ m.self_of_nhds)), add_sub_cancel]

private theorem IsProjectiveLatticeEmbedding.exists_constant_derivative_lifts (h : IsProjectiveLatticeEmbedding f Λ) (h' : IsProjectiveLatticeEmbedding f' Λ')
    (k : ∀ z, ∃ z', ∃ a : ℂ, f z = a • f' z') : ∃ T : (Fin g → ℂ) →L[ℂ] Fin g → ℂ, ∀ w, ∃ P, AnalyticAt ℂ P w ∧
      (∀ᶠ z in 𝓝 w, ∃ a : ℂ, f z = a • f' (P z)) ∧ ∀ᶠ z in 𝓝 w, fderiv ℂ P z = T := by
  choose P hAnalyticP hP using h.exists_local_analytic_lift h' k
  have controlled_approx_of_same_point (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(hAnalyticP w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact h.fderiv_eq_of_local_lifts h' (hAnalyticP z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (hAnalyticP w).fderiv.differentiableAt.congr_of_eventuallyEq (controlled_approx_of_same_point w)
  have remaining_condition (z w) (m : z - w ∈ Λ) : fderiv ℂ (P z) z = fderiv ℂ (P w) w := by
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    rw [← fderiv_comp_add_right]
    refine h.fderiv_eq_of_local_lifts h' ((hAnalyticP _).continuousAt.comp c) (hAnalyticP w).continuousAt ?_ (hP w)
    filter_upwards [c.eventually (hP (w + v))] with x ⟨a, e⟩
    obtain ⟨b, e'⟩ := (h.fibre x (x + v)).2 (by simpa using m)
    exact ⟨b * a, by rw [e', e, mul_smul]⟩
  obtain ⟨K, hK, cover⟩ := h.compact
  obtain ⟨T, hT⟩ := d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    exact ⟨w, hw, (remaining_condition z w m).symm⟩))
  exact ⟨T, fun w => ⟨P w, hAnalyticP w, hP w, (controlled_approx_of_same_point w).mono fun z hz => hz ▸ hT z⟩⟩

theorem IsProjectiveLatticeEmbedding.exists_linear_period_map (h : IsProjectiveLatticeEmbedding f Λ) (h' : IsProjectiveLatticeEmbedding f' Λ') (k : ∀ z, ∃ z', ∃ a : ℂ, f z = a • f' z')
    (k₀ : ∃ a : ℂ, f 0 = a • f' 0) : ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ Λ' ↔ v ∈ Λ) ∧
      ∀ z, ∃ a : ℂ, f z = a • f' (T z) := by
  obtain ⟨T, hT⟩ := h.exists_constant_derivative_lifts h' k
  have lc : IsLocallyConstant fun z => ∃ a : ℂ, f z = a • f' (T z) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨P, hAnalyticP, hP, d⟩ := hT w
    obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hAnalyticP.eventually_analyticAt.and d)
    filter_upwards [hP, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    have e : P z - T z = P w - T w := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ)
      (f := fun x => P x - T x) (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt, (hr x hx).2, T.fderiv, sub_self,
          Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀)
    rw [← h.sub_mem_iff_proportional h' z₁, ← h.sub_mem_iff_proportional h' hP.self_of_nhds, e]
  have all (z) : ∃ a : ℂ, f z = a • f' (T z) := by
    rw [lc.apply_eq_of_preconnectedSpace z 0, map_zero]
    exact k₀
  have mem (v) : T v ∈ Λ' ↔ v ∈ Λ := by
    rw [← sub_zero (T v), h.sub_mem_iff_proportional h' (all v)]
    refine ⟨fun e => sub_zero v ▸ h.sub_mem_of_proportional e k₀, fun m => ?_⟩
    obtain ⟨a, e⟩ := k₀
    obtain ⟨b, e'⟩ := (h.fibre v 0).2 (by simpa using m)
    exact ⟨b * a, by rw [e', e, mul_smul]⟩
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hWitness => by
    have t : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)
    obtain ⟨s, e, s₀⟩ := (((t.eventually h.eventually_eq_zero_of_mem_lattice).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    exact (smul_eq_zero.1 (e ((mem _).1 (by simp [hWitness])))).resolve_left s₀
  exact ⟨LinearEquiv.ofInjectiveEndo T.toLinearMap inj, mem, all⟩

end PeriodLatticeRealization
