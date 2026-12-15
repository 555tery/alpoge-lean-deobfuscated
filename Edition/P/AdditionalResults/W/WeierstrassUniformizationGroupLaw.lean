/- Reading edition
Derives the Weierstrass addition formulas analytically and proves that the shifted
uniformization map is a surjective additive map with kernel equal to the period lattice.
-/

import Mathlib
import P.AdditionalResults.W.WeierstrassUniformizationAndIsogenies

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization

open Filter Topology

noncomputable section


theorem period_lattice_countable2 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  refine (Set.countable_range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂)).mono ?_
  intro x hx
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
  exact ⟨(m, n), h⟩

theorem countable_compl_preconnected {S : Set ℂ} (hS : S.Countable) : IsPreconnected Sᶜ :=
  (hS.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem eventually_ne_zero_of_analytic {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (hFNonvanish : F p ≠ 0) {x : ℂ} (hx : x ∈ O) :
    ∀ᶠ z in 𝓝[≠] x, F z ≠ 0 := by
  rcases (hF x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hp) hFNonvanish
  · exact h

theorem analytic_zero_set_countable {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (hFNonvanish : F p ≠ 0) :
    {z | z ∈ O ∧ F z = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h := eventually_ne_zero_of_analytic hc hF hp hFNonvanish hx.1
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz hPointSupport
  by_contra hNonzero
  exact hz hNonzero hPointSupport.2

theorem entire_lattice_periodic_constant (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z) (z w : ℂ) : g z = g w :=
  hg.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice _
    hg.continuous fun z l hl => hp z l hl).isBounded z w

theorem weierstrass_p_split_lattice_term (L : PeriodPair) {l₀ : ℂ} (h : l₀ ∈ L.lattice) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept l₀ z + (1 / (z - l₀) ^ 2 - 1 / l₀ ^ 2) :=
  (L.weierstrassPExcept_add ⟨l₀, h⟩ z).symm

theorem weierstrass_p_add_period (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.weierstrassP L (z + l) = PeriodPair.weierstrassP L z :=
  L.weierstrassP_add_coe z ⟨l, hl⟩

theorem deriv_weierstrass_p_add_period (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.derivWeierstrassP L (z + l) = PeriodPair.derivWeierstrassP L z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

theorem exists_weierstrass_p_preimage (L : PeriodPair) (x0 : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0 := by
  classical
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (PeriodPair.weierstrassP L z - x0)⁻¹
    with hgDef
  have hdiff : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hQ : AnalyticAt ℂ (L.weierstrassPExcept z) z := L.analyticAt_weierstrassPExcept z
      have hA : AnalyticAt ℂ (fun u => (u - z) ^ 2 /
          (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0))) z := by
        apply AnalyticAt.div (by fun_prop) (by fun_prop)
        simp
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with u hu
      by_cases hUEqZ : u = z
      · subst hUEqZ; simp [hgDef, hz]
      · have huNotMem : u ∉ L.lattice := fun h => hu ⟨h, hUEqZ⟩
        have hsub : u - z ≠ 0 := sub_ne_zero.mpr hUEqZ
        have hrel : PeriodPair.weierstrassP L u - x0 =
            (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0)) / (u - z) ^ 2 := by
          rw [weierstrass_p_split_lattice_term L hz u]
          field_simp
          ring
        simp only [hgDef, huNotMem, if_false]
        rw [hrel, inv_div]
    · have hA : AnalyticAt ℂ (fun u => (PeriodPair.weierstrassP L u - x0)⁻¹) z :=
        ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv
          (sub_ne_zero.mpr (hcon z hz))
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
      have hu' : u ∉ L.lattice := hu
      simp [hgDef, hu']
  have hper : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z := by
    intro z l hl
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl
    simp only [hgDef, hmem, weierstrass_p_add_period L z hl]
  have h1 := entire_lattice_periodic_constant L hdiff hper (L.ω₁ / 2) 0
  have hn : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  simp only [hgDef, hn, if_false, Submodule.zero_mem, if_true] at h1
  exact inv_ne_zero (sub_ne_zero.mpr (hcon _ hn)) h1


theorem weierstrass_p_no_analytic_extension (L : PeriodPair) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ¬ (PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] G) := by
  intro h
  have h1 := L.order_weierstrassP 0 (Submodule.zero_mem _)
  rw [meromorphicOrderAt_congr h] at h1
  have h2 := hG.meromorphicOrderAt_nonneg
  rw [h1] at h2
  have h3 : ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by simpa using h2
  exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)

theorem eventually_off_lattice_near_zero (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
  exact fun h => hz' ⟨h, hz⟩

theorem exists_weierstrass_p_ne (L : PeriodPair) (a : ℂ) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.weierstrassP L p ≠ a := by
  by_contra h
  push Not at h
  apply weierstrass_p_no_analytic_extension L (analyticAt_const (v := a))
  filter_upwards [eventually_off_lattice_near_zero L] with z hz
  exact h z hz

theorem exists_deriv_weierstrass_p_ne_zero (L : PeriodPair) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L p ≠ 0 := by
  by_contra h
  push Not at h
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := countable_compl_preconnected (period_lattice_countable2 L)
  have hd : DifferentiableOn ℂ (PeriodPair.weierstrassP L) (L.lattice : Set ℂ)ᶜ :=
    L.differentiableOn_weierstrassP
  have hd' : Set.EqOn (deriv (PeriodPair.weierstrassP L)) 0 (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    rw [PeriodPair.deriv_weierstrassP]
    exact h z hz
  obtain ⟨p, hp, hNonzero⟩ := exists_weierstrass_p_ne L (PeriodPair.weierstrassP L (L.ω₁ / 2))
  exact hNonzero (hO.is_const_of_deriv_eq_zero hc hd hd' hp L.ω₁_div_two_notMem_lattice)

theorem hasDerivAt_weierstrassP2 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

theorem eventually_deriv_weierstrass_p_sq (L : PeriodPair) {v : ℂ} (hWitness : v ∉ L.lattice) :
    (fun z => PeriodPair.derivWeierstrassP L z ^ 2) =ᶠ[𝓝 v]
      (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 - L.g₂ * PeriodPair.weierstrassP L z - L.g₃) := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hWitness] with z hz
  exact L.derivWeierstrassP_sq z hz

theorem has_deriv_at_deriv_weierstrass_p2 (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) u := by
  have hA : AnalyticAt ℂ (PeriodPair.derivWeierstrassP L) u :=
    L.analyticOnNhd_derivWeierstrassP u hu
  suffices hs : deriv (PeriodPair.derivWeierstrassP L) u =
      6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2 by
    rw [← hs]; exact hA.differentiableAt.hasDerivAt
  have key : ∀ v, v ∉ L.lattice → PeriodPair.derivWeierstrassP L v ≠ 0 →
      deriv (PeriodPair.derivWeierstrassP L) v =
        6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2 := by
    intro v hWitness hNonzero
    have hD := (L.analyticOnNhd_derivWeierstrassP v hWitness).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun z => PeriodPair.derivWeierstrassP L z ^ 2)
        (2 * PeriodPair.derivWeierstrassP L v * deriv (PeriodPair.derivWeierstrassP L) v) v := by
      exact (hD.fun_pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 -
          L.g₂ * PeriodPair.weierstrassP L z - L.g₃)
        ((12 * PeriodPair.weierstrassP L v ^ 2 - L.g₂) * PeriodPair.derivWeierstrassP L v) v := by
      have hP := hasDerivAt_weierstrassP2 L hWitness
      exact ((((hP.fun_pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃).congr_deriv
        (by norm_num; ring)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (eventually_deriv_weierstrass_p_sq L hWitness))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hNonzero)
    linear_combination h3
  obtain ⟨p, hp, hpne⟩ := exists_deriv_weierstrass_p_ne_zero L
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := countable_compl_preconnected (period_lattice_countable2 L)
  have hiso := eventually_ne_zero_of_analytic hc L.analyticOnNhd_derivWeierstrassP hp hpne hu
  have hcont : ContinuousAt (fun v => deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2)) u := by
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u := hA.deriv.continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u :=
      (L.analyticOnNhd_weierstrassP u hu).continuousAt
    exact h1.sub (((h2.pow 2).const_mul 6).sub continuousAt_const)
  have hEventually25 : ∀ᶠ v in 𝓝[≠] u, deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2) = 0 := by
    filter_upwards [hiso, mem_nhdsWithin_of_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with v hWitness hValuation7
    rw [key v hValuation7 hWitness, sub_self]
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hEventually25.mono fun v hWitness => hWitness.symm))
  exact sub_eq_zero.mp this

theorem is_open_ne_of_continuous_on {O : Set ℂ} (hO : IsOpen O) {F : ℂ → ℂ} (hF : ContinuousOn F O) (b : ℂ) :
    IsOpen {z | z ∈ O ∧ F z ≠ b} :=
  hF.isOpen_inter_preimage hO isOpen_ne

theorem preconnected_of_countable_compl {V : Set ℂ} (h : Vᶜ.Countable) : IsPreconnected V := by
  simpa using countable_compl_preconnected h

theorem nonempty_of_countable_compl {V : Set ℂ} (h : Vᶜ.Countable) : V.Nonempty := by
  simpa using (h.dense_compl ℂ).nonempty

theorem add_period_mem_lattice_iff (L : PeriodPair) {z l : ℂ} (hl : l ∈ L.lattice) :
    z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl

theorem first_period_ne_zero3 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

theorem period_int_multiples_eq_imp_zero (L : PeriodPair) {m n : ℤ} (h : (m : ℂ) * L.ω₁ = n * L.ω₂) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (-(n : ℝ)) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h)
  refine ⟨by exact_mod_cast this.1, ?_⟩
  have h2 := this.2
  exact_mod_cast neg_eq_zero.mp h2

theorem critical_weierstrass_value_simple (L : PeriodPair) {z₁ : ℂ} (hz₁ : z₁ ∉ L.lattice)
    (hd : PeriodPair.derivWeierstrassP L z₁ = 0) :
    12 * PeriodPair.weierstrassP L z₁ ^ 2 ≠ L.g₂ := by
  intro hg
  obtain ⟨a, ha⟩ : ∃ a, PeriodPair.weierstrassP L z₁ = a := ⟨_, rfl⟩
  rw [ha] at hg
  have hDerivSq2 := L.derivWeierstrassP_sq z₁ hz₁
  rw [hd, ha] at hDerivSq2
  have hg3 : L.g₃ = -8 * a ^ 3 := by linear_combination hDerivSq2 + a * hg
  have fac : ∀ z, z ∉ L.lattice → PeriodPair.derivWeierstrassP L z ^ 2 =
      4 * (PeriodPair.weierstrassP L z - a) ^ 2 * (PeriodPair.weierstrassP L z + 2 * a) := by
    intro z hz
    linear_combination L.derivWeierstrassP_sq z hz + PeriodPair.weierstrassP L z * hg - hg3
  set V : Set ℂ := {z | z ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L z ≠ 0 ∧
      PeriodPair.weierstrassP L z ≠ a} with hV
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := countable_compl_preconnected (period_lattice_countable2 L)
  have hVopen : IsOpen V := by
    have hDerivCont := is_open_ne_of_continuous_on hO L.differentiableOn_derivWeierstrassP.continuousOn 0
    have := is_open_ne_of_continuous_on hDerivCont (L.differentiableOn_weierstrassP.continuousOn.mono
      (fun z hz => hz.1)) a
    convert this using 1
    ext z
    simp [hV, and_assoc]
  have hVc : Vᶜ.Countable := by
    obtain ⟨p1, hp1, hP1Spec⟩ := exists_deriv_weierstrass_p_ne_zero L
    obtain ⟨p2, hp2, hP2Spec⟩ := exists_weierstrass_p_ne L a
    have hA2 : AnalyticOnNhd ℂ (fun z => PeriodPair.weierstrassP L z - a)
        (L.lattice : Set ℂ)ᶜ := fun z hz => (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    have c1 := analytic_zero_set_countable hc L.analyticOnNhd_derivWeierstrassP hp1 hP1Spec
    have c2 := analytic_zero_set_countable hc hA2 hp2 (sub_ne_zero.mpr hP2Spec)
    refine ((period_lattice_countable2 L).union (c1.union c2)).mono ?_
    intro z hz
    by_cases hZNotMemL : z ∈ L.lattice
    · exact Or.inl hZNotMemL
    · right
      by_cases hD0 : PeriodPair.derivWeierstrassP L z = 0
      · exact Or.inl ⟨hZNotMemL, hD0⟩
      · right
        refine ⟨hZNotMemL, ?_⟩
        by_contra hPa
        exact hz ⟨hZNotMemL, hD0, fun e => hPa (sub_eq_zero.mpr e)⟩
  have hVPreconnected : IsPreconnected V := preconnected_of_countable_compl hVc
  obtain ⟨p, hp⟩ := nonempty_of_countable_compl hVc
  have hVAddLattice : ∀ z ∈ V, ∀ l ∈ L.lattice, z + l ∈ V := by
    intro z hz l hl
    refine ⟨fun e => hz.1 ((add_period_mem_lattice_iff L hl).mp e), ?_, ?_⟩
    · rw [deriv_weierstrass_p_add_period L z hl]; exact hz.2.1
    · rw [weierstrass_p_add_period L z hl]; exact hz.2.2
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z => PeriodPair.derivWeierstrassP L z /
      (2 * (PeriodPair.weierstrassP L z - a)) := ⟨_, rfl⟩
  have hPeriodic4 : ∀ z, ∀ l ∈ L.lattice, h (z + l) = h z := by
    intro z l hl
    rw [hh]
    simp only [weierstrass_p_add_period L z hl, deriv_weierstrass_p_add_period L z hl]
  have hsq : ∀ z ∈ V, h z ^ 2 = PeriodPair.weierstrassP L z + 2 * a := by
    intro z hz
    have hNonzero : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    rw [hh, div_pow, fac z hz.1]
    field_simp
    ring
  have hDerivH : ∀ z ∈ V, HasDerivAt h (PeriodPair.weierstrassP L z - a) z := by
    intro z hz
    have hNonzero : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    have hne2 : 2 * (PeriodPair.weierstrassP L z - a) ≠ 0 := mul_ne_zero two_ne_zero hNonzero
    have h1 := (has_deriv_at_deriv_weierstrass_p2 L hz.1).div (((hasDerivAt_weierstrassP2 L hz.1).sub_const a).const_mul 2) hne2
    rw [hh]
    refine h1.congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hne2)]
    linear_combination (-2) * fac z hz.1 + (PeriodPair.weierstrassP L z - a) * hg
  by_cases ha0 : a = 0
  · have hG : ∀ z ∈ V, HasDerivAt (fun z => (h z)⁻¹ + z) 0 z := by
      intro z hz
      have hNonzero : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
      have hHzNe : h z ≠ 0 := by
        rw [hh]; exact div_ne_zero hz.2.1 (mul_ne_zero two_ne_zero hNonzero)
      have hP0 : PeriodPair.weierstrassP L z ≠ 0 := by
        have := hz.2.2; rwa [ha0] at this
      have h1 := ((hDerivH z hz).inv hHzNe).add (hasDerivAt_id' z)
      refine h1.congr_deriv ?_
      rw [hsq z hz, ha0, sub_zero, mul_zero, add_zero, neg_div, div_self hP0]
      ring
    have hInvAddDiff : DifferentiableOn ℂ (fun z => (h z)⁻¹ + z) V :=
      fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have hDerivZero7 : Set.EqOn (deriv (fun z => (h z)⁻¹ + z)) 0 V := fun z hz => (hG z hz).deriv
    have hp1 : p + L.ω₁ ∈ V := hVAddLattice p hp L.ω₁ L.ω₁_mem_lattice
    have e := hVopen.is_const_of_deriv_eq_zero hVPreconnected hInvAddDiff hDerivZero7 hp1 hp
    simp only [hPeriodic4 p L.ω₁ L.ω₁_mem_lattice] at e
    exact first_period_ne_zero3 L (by linear_combination e)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 * a) two_pos
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      linear_combination -hs / 3
    have hwit : ∀ z ∈ V, ∀ t : ℂ, t ^ 2 = s ^ 2 → h z = t → False := by
      intro z hz t ht e
      have e2 := hsq z hz
      rw [e, ht] at e2
      exact hz.2.2 (by linear_combination -e2 + hs)
    have hRiccati : ∀ z ∈ V, HasDerivAt h (h z ^ 2 - s ^ 2) z := by
      intro z hz
      refine (hDerivH z hz).congr_deriv ?_
      rw [hsq z hz, hs]
      ring
    have hq : ∀ z ∈ V, HasDerivAt
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) 0 z := by
      intro z hz
      have hNonzero : h z + s ≠ 0 := fun e =>
        hwit z hz (-s) (by ring) (by linear_combination e)
      have h1 := (((hRiccati z hz).sub_const s).div ((hRiccati z hz).add_const s) hNonzero).mul
        (((hasDerivAt_id' z).const_mul (-(2 * s))).cexp)
      refine h1.congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp
      ring
    have hInvAddDiff : DifferentiableOn ℂ
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) V :=
      fun z hz => (hq z hz).differentiableAt.differentiableWithinAt
    have hDerivZero7 : Set.EqOn
        (deriv (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z))) 0 V :=
      fun z hz => (hq z hz).deriv
    have key : ∀ l ∈ L.lattice, Complex.exp (-(2 * s) * l) = 1 := by
      intro l hl
      have hPlusMem : p + l ∈ V := hVAddLattice p hp l hl
      have e := hVopen.is_const_of_deriv_eq_zero hVPreconnected hInvAddDiff hDerivZero7 hPlusMem hp
      simp only [hPeriodic4 p l hl] at e
      have hRatioNe : (h p - s) / (h p + s) ≠ 0 :=
        div_ne_zero (fun e' => hwit p hp s rfl (by linear_combination e'))
          (fun e' => hwit p hp (-s) (by ring) (by linear_combination e'))
      rw [mul_add, Complex.exp_add] at e
      have hRatioExp : (h p - s) / (h p + s) * Complex.exp (-(2 * s) * p) *
          (Complex.exp (-(2 * s) * l) - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.mp hRatioExp with hFactorZero | hFactorZero
      · exact absurd hFactorZero (mul_ne_zero hRatioNe (Complex.exp_ne_zero _))
      · exact sub_eq_zero.mp hFactorZero
    obtain ⟨n1, hn1⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₁_mem_lattice)
    obtain ⟨periodIndex, hn2⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₂_mem_lattice)
    have h2s : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hs0)
    have hrel : (periodIndex : ℂ) * L.ω₁ = n1 * L.ω₂ := by
      have hCombZero : -(2 * s) * ((periodIndex : ℂ) * L.ω₁ - n1 * L.ω₂) = 0 := by
        linear_combination (periodIndex : ℂ) * hn1 - (n1 : ℂ) * hn2
      linear_combination (mul_eq_zero.mp hCombZero).resolve_left h2s
    obtain ⟨_, hRelEq⟩ := period_int_multiples_eq_imp_zero L hrel
    have hOmegaZero : -(2 * s) * L.ω₁ = 0 := by rw [hn1, hRelEq]; simp
    rcases mul_eq_zero.mp hOmegaZero with hTwoSZero | hTwoSZero
    · exact h2s hTwoSZero
    · exact first_period_ne_zero3 L hTwoSZero

theorem uniformization_nonsingular (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c).toAffine.Nonsingular (CyclicIsogenyBounds.PeriodMethod.U.hxPowPos L c z) (CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2 L z) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  have hDerivSq2 := L.derivWeierstrassP_sq z hz
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve, CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2]
    linear_combination (1 / 4) * hDerivSq2
  · by_cases hd : PeriodPair.derivWeierstrassP L z = 0
    · left
      have hns := critical_weierstrass_value_simple L hz hd
      intro e
      apply hns
      simp only [CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve, CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2] at e
      linear_combination -4 * e
    · right
      intro e
      apply hd
      simp only [CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve, CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2] at e
      linear_combination e

theorem uniformization_eq_affine_of_off_lattice (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) z = .some _ _ (uniformization_nonsingular L c hz) := by
  unfold CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2
  rw [dif_pos ⟨hz, uniformization_nonsingular L c hz⟩]

theorem uniformization_zero_of_mem_lattice (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∈ L.lattice) :
    CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) z = 0 := by
  unfold CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2
  rw [dif_neg (fun h => h.1 hz)]

theorem weierstrass_p_split_zero (L : PeriodPair) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  rw [weierstrass_p_split_lattice_term L (Submodule.zero_mem _) z]
  simp

theorem deriv_weierstrass_p_split_zero (L : PeriodPair) (z : ℂ) :
    PeriodPair.derivWeierstrassP L z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h : L.derivWeierstrassPExcept 0 z = PeriodPair.derivWeierstrassP L z + 2 / (z - 0) ^ 3 :=
    L.derivWeierstrassPExcept_def ⟨0, Submodule.zero_mem _⟩ z
  rw [sub_zero] at h
  linear_combination -h

theorem has_deriv_at_weierstrass_p_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.weierstrassP L (w - t))
      (-PeriodPair.derivWeierstrassP L (w - z)) z := by
  have h1 := (hasDerivAt_weierstrassP2 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

theorem has_deriv_at_deriv_weierstrass_p_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.derivWeierstrassP L (w - t))
      (-(6 * PeriodPair.weierstrassP L (w - z) ^ 2 - L.g₂ / 2)) z := by
  have h1 := (has_deriv_at_deriv_weierstrass_p2 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

def secantDomain (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∉ L.lattice ∧ w - z ∉ L.lattice ∧
    PeriodPair.weierstrassP L z ≠ PeriodPair.weierstrassP L (w - z)}

def secantSlope (L : PeriodPair) (w z : ℂ) : ℂ :=
  (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
    (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)))

theorem reflected_lattice_countable (L : PeriodPair) (w : ℂ) : {z : ℂ | w - z ∈ L.lattice}.Countable := by
  refine ((period_lattice_countable2 L).image (fun l => w - l)).mono ?_
  intro z hz
  exact ⟨w - z, hz, by ring⟩

theorem joint_off_lattice_open (L : PeriodPair) (w : ℂ) :
    IsOpen {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := by
  have h1 : IsOpen {z : ℂ | z ∉ L.lattice} := L.isClosed_lattice.isOpen_compl
  have h2 : IsOpen {z : ℂ | w - z ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

theorem joint_off_lattice_compl_countable (L : PeriodPair) (w : ℂ) :
    ({z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice})ᶜ.Countable := by
  refine ((period_lattice_countable2 L).union (reflected_lattice_countable L w)).mono ?_
  intro z hz
  by_cases h : z ∈ L.lattice
  · exact Or.inl h
  · right
    by_contra h'
    exact hz ⟨h, h'⟩

theorem analytic_at_weierstrass_p_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.weierstrassP L (w - t)) z :=
  (L.analyticOnNhd_weierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem analytic_at_deriv_weierstrass_p_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.derivWeierstrassP L (w - t)) z :=
  (L.analyticOnNhd_derivWeierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem secant_domain_open (L : PeriodPair) (w : ℂ) : IsOpen (secantDomain L w) := by
  have hF : ContinuousOn
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := fun z hz =>
    ((L.analyticOnNhd_weierstrassP z hz.1).continuousAt.sub
      (analytic_at_weierstrass_p_sub L hz.2).continuousAt).continuousWithinAt
  have := is_open_ne_of_continuous_on (joint_off_lattice_open L w) hF 0
  convert this using 1
  ext z
  simp [secantDomain, sub_eq_zero, and_assoc]

theorem secant_domain_compl_countable (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (secantDomain L w)ᶜ.Countable := by
  have hpc : IsPreconnected {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    preconnected_of_countable_compl (joint_off_lattice_compl_countable L w)
  have hA : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    fun z hz => (L.analyticOnNhd_weierstrassP z hz.1).sub (analytic_at_weierstrass_p_sub L hz.2)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hwit : ∃ p ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice},
      PeriodPair.weierstrassP L p - PeriodPair.weierstrassP L (w - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply weierstrass_p_no_analytic_extension L (analytic_at_weierstrass_p_sub L hw0)
    have hEventually25 : ∀ᶠ t in 𝓝 (0:ℂ), w - t ∉ L.lattice :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw0)
    filter_upwards [eventually_off_lattice_near_zero L, mem_nhdsWithin_of_mem_nhds hEventually25] with t mem_one_of_forall_height_one_localization hMemImage6
    exact sub_eq_zero.mp (hcon t ⟨mem_one_of_forall_height_one_localization, hMemImage6⟩)
  obtain ⟨p, hp, hpne⟩ := hwit
  have c1 := analytic_zero_set_countable hpc hA hp hpne
  refine ((joint_off_lattice_compl_countable L w).union c1).mono ?_
  intro z hz
  by_cases h : z ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice}
  · right
    refine ⟨h, ?_⟩
    by_contra h'
    exact hz ⟨h.1, h.2, fun e => h' (sub_eq_zero.mpr e)⟩
  · exact Or.inl h

theorem secant_nhds_zero_ne_bot (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (𝓝[secantDomain L w] (0:ℂ)).NeBot := by
  have hd : Dense (secantDomain L w) := by simpa using (secant_domain_compl_countable L hw).dense_compl ℂ
  exact mem_closure_iff_nhdsWithin_neBot.mp (hd.closure_eq ▸ Set.mem_univ _)

theorem secant_nhds_le_punctured (L : PeriodPair) (w : ℂ) : 𝓝[secantDomain L w] (0:ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ (fun z hz h => hz.1 (by rw [Set.mem_singleton_iff.mp h]; exact Submodule.zero_mem _))

theorem has_deriv_at_secant_slope (L : PeriodPair) {w z : ℂ} (hz : z ∈ secantDomain L w) :
    HasDerivAt (secantSlope L w) (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) z := by
  have hNonzero : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hne2 := mul_ne_zero (two_ne_zero (α := ℂ)) hNonzero
  have h1 := ((has_deriv_at_deriv_weierstrass_p2 L hz.1).sub (has_deriv_at_deriv_weierstrass_p_sub L hz.2.1)).div
    (((hasDerivAt_weierstrassP2 L hz.1).sub (has_deriv_at_weierstrass_p_sub L hz.2.1)).const_mul 2) hne2
  have e1 := L.derivWeierstrassP_sq z hz.1
  have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
  show HasDerivAt (fun t => (PeriodPair.derivWeierstrassP L t - PeriodPair.derivWeierstrassP L (w - t)) /
    (2 * (PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L (w - t)))) _ z
  refine h1.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_eq_iff (pow_ne_zero 2 hne2)]
  linear_combination -2 * e1 + 2 * e2

theorem secant_slope_mul_difference (L : PeriodPair) {w z : ℂ} (hz : z ∈ secantDomain L w) :
    2 * secantSlope L w z * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) =
      PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z) := by
  have hNonzero : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  unfold secantSlope
  calc _ = (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) *
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) := by ring
    _ = _ := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hNonzero)

theorem secant_slope_pole_decomposition (z m q r p2 d2 BoundedGeneratingFamily hzPrimeBound : ℂ) (hZNe2 : z ≠ 0) (hNonzero : BoundedGeneratingFamily - p2 ≠ 0)
    (hPz : BoundedGeneratingFamily = q + 1 / z ^ 2) (hDz : hzPrimeBound = r - 2 / z ^ 3) (hl : 2 * m * (BoundedGeneratingFamily - p2) = hzPrimeBound - d2) :
    1 + z ^ 2 * (q - p2) ≠ 0 ∧
      m = -1 / z + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) := by
  have hP2 : z ^ 2 * BoundedGeneratingFamily = z ^ 2 * q + 1 := by
    rw [hPz, mul_add, mul_one_div_cancel (pow_ne_zero 2 hZNe2)]
  have hCubeMul : z ^ 3 * hzPrimeBound = z ^ 3 * r - 2 := by
    rw [hDz, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 3 hZNe2)]
  have hQuadEq : 1 + z ^ 2 * (q - p2) = z ^ 2 * (BoundedGeneratingFamily - p2) := by linear_combination -hP2
  have hden : 1 + z ^ 2 * (q - p2) ≠ 0 := by
    rw [hQuadEq]; exact mul_ne_zero (pow_ne_zero 2 hZNe2) hNonzero
  refine ⟨hden, ?_⟩
  have key : m * (z * (1 + z ^ 2 * (q - p2))) =
      -(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2) := by
    linear_combination (z ^ 3 / 2) * hl - (m * z) * hP2 + (1 / 2) * hCubeMul
  have hm' : m = (-(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2)) /
      (z * (1 + z ^ 2 * (q - p2))) := by
    rw [eq_div_iff (mul_ne_zero hZNe2 hden)]; exact key
  rw [hm']
  field_simp
  try ring

theorem secant_x_pole_cancellation (c z m q r p2 d2 BoundedGeneratingFamily hzPrimeBound : ℂ) (hZNe2 : z ≠ 0) (hNonzero : BoundedGeneratingFamily - p2 ≠ 0)
    (hPz : BoundedGeneratingFamily = q + 1 / z ^ 2) (hDz : hzPrimeBound = r - 2 / z ^ 3) (hl : 2 * m * (BoundedGeneratingFamily - p2) = hzPrimeBound - d2) :
    m ^ 2 - c - (BoundedGeneratingFamily - c / 3) - (p2 - c / 3) =
      -2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) +
        z ^ 2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) ^ 2 - c -
          (q - c / 3) - (p2 - c / 3) := by
  obtain ⟨hden, hm⟩ := secant_slope_pole_decomposition z m q r p2 d2 BoundedGeneratingFamily hzPrimeBound hZNe2 hNonzero hPz hDz hl
  rw [hm, hPz]
  field_simp
  ring

theorem secant_y_pole_cancellation (c z m q r p2 d2 BoundedGeneratingFamily hzPrimeBound PowerOfTwoConstraints : ℂ) (hZNe2 : z ≠ 0) (hNonzero : BoundedGeneratingFamily - p2 ≠ 0)
    (hPz : BoundedGeneratingFamily = q + 1 / z ^ 2) (hDz : hzPrimeBound = r - 2 / z ^ 3) (hl : 2 * m * (BoundedGeneratingFamily - p2) = hzPrimeBound - d2) :
    -(hzPrimeBound / 2 + m * ((PowerOfTwoConstraints - c / 3) - (BoundedGeneratingFamily - c / 3))) =
      -(r / 2 + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) * (PowerOfTwoConstraints - q) -
        ((PowerOfTwoConstraints - p2) / z + z * (PowerOfTwoConstraints - q) * (q - p2) + (r - d2) / 2) / (1 + z ^ 2 * (q - p2))) := by
  obtain ⟨hden, hm⟩ := secant_slope_pole_decomposition z m q r p2 d2 BoundedGeneratingFamily hzPrimeBound hZNe2 hNonzero hPz hDz hl
  rw [hm, hPz, hDz]
  field_simp
  ring

theorem tendsto_within_zero_of_continuous {F : ℂ → ℂ} {s : Set ℂ} (h : ContinuousAt F 0) :
    Tendsto F (𝓝[s] 0) (𝓝 (F 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

theorem secant_remainder_continuous_zero (L : PeriodPair) {w : ℂ} (hw0 : w - 0 ∉ L.lattice) :
    ContinuousAt (fun t => (t * L.derivWeierstrassPExcept 0 t / 2 + L.weierstrassPExcept 0 t -
      t * PeriodPair.derivWeierstrassP L (w - t) / 2 - PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) 0 := by
  have hWpCont := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hDerivCont2 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (analytic_at_weierstrass_p_sub L hw0).continuousAt
  have hCont14 := (analytic_at_deriv_weierstrass_p_sub L hw0).continuousAt
  have hDenomNe11 : (1 : ℂ) + id 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  exact (((((continuousAt_id.mul hDerivCont2).div_const 2).add hWpCont).sub
    ((continuousAt_id.mul hCont14).div_const 2)).sub hPc).div
    (continuousAt_const.add ((continuousAt_id.pow 2).mul (hWpCont.sub hPc))) hDenomNe11

theorem secant_addition_x (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ secantDomain L w, secantSlope L w z ^ 2 - c - (PeriodPair.weierstrassP L z - c / 3) -
      (PeriodPair.weierstrassP L (w - z) - c / 3) = PeriodPair.weierstrassP L w - c / 3 := by
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun t => secantSlope L w t ^ 2 - c -
      (PeriodPair.weierstrassP L t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have hXDerivZero : ∀ z ∈ secantDomain L w, HasDerivAt X 0 z := by
    intro z hz
    have h1 := ((((has_deriv_at_secant_slope L hz).fun_pow 2).sub_const c).sub
      ((hasDerivAt_weierstrassP2 L hz.1).sub_const (c / 3))).sub
        ((has_deriv_at_weierstrass_p_sub L hz.2.1).sub_const (c / 3))
    rw [hX]
    refine h1.congr_deriv ?_
    have hl := secant_slope_mul_difference L hz
    norm_num
    linear_combination hl
  obtain ⟨K, hK⟩ := (secant_domain_open L w).exists_is_const_of_deriv_eq_zero
    (preconnected_of_countable_compl (secant_domain_compl_countable L hw))
    (fun z hz => (hXDerivZero z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hXDerivZero z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hWpCont := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hPc := (analytic_at_weierstrass_p_sub L hw0).continuousAt
  obtain ⟨nu, hNuDef4⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have hNuCont : ContinuousAt nu 0 := by rw [hNuDef4]; exact secant_remainder_continuous_zero L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -2 * nu t + t ^ 2 * nu t ^ 2 - c -
      (L.weierstrassPExcept 0 t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have hECont : ContinuousAt E 0 := by
    rw [hE]
    exact ((((continuousAt_const.mul hNuCont).add ((continuousAt_id.pow 2).mul (hNuCont.pow 2))).sub
      continuousAt_const).sub (hWpCont.sub continuousAt_const)).sub (hPc.sub continuousAt_const)
  have hEZero : E 0 = PeriodPair.weierstrassP L w - c / 3 := by
    rw [hE, hNuDef4]
    simp
    try ring
  have hXEqE : ∀ z ∈ secantDomain L w, X z = E z := by
    intro z hz
    have hZNe2 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hX, hE, hNuDef4]
    exact secant_x_pole_cancellation c z (secantSlope L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z) hZNe2
      (sub_ne_zero.mpr hz.2.2) (weierstrass_p_split_zero L z) (deriv_weierstrass_p_split_zero L z) (secant_slope_mul_difference L hz)
  have := secant_nhds_zero_ne_bot L hw
  have h1 : Tendsto E (𝓝[secantDomain L w] 0) (𝓝 (E 0)) := tendsto_within_zero_of_continuous hECont
  have h2 : Tendsto E (𝓝[secantDomain L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← hXEqE z hz, hK z hz])
  have hKEq5 : K = PeriodPair.weierstrassP L w - c / 3 := by rw [tendsto_nhds_unique h2 h1, hEZero]
  intro z hz
  have := hK z hz
  rw [hX] at this
  exact this.trans hKEq5

theorem secant_addition_y (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ secantDomain L w, -(PeriodPair.derivWeierstrassP L z / 2 + secantSlope L w z *
      ((PeriodPair.weierstrassP L w - c / 3) - (PeriodPair.weierstrassP L z - c / 3))) =
        PeriodPair.derivWeierstrassP L w / 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ℂ, Y = fun t => -(PeriodPair.derivWeierstrassP L t / 2 +
      secantSlope L w t * ((PeriodPair.weierstrassP L w - c / 3) -
        (PeriodPair.weierstrassP L t - c / 3))) := ⟨_, rfl⟩
  have hYDerivZero : ∀ z ∈ secantDomain L w, HasDerivAt Y 0 z := by
    intro z hz
    have h1 := (((has_deriv_at_deriv_weierstrass_p2 L hz.1).div_const 2).add ((has_deriv_at_secant_slope L hz).mul
      ((hasDerivAt_const z (PeriodPair.weierstrassP L w - c / 3)).sub
        ((hasDerivAt_weierstrassP2 L hz.1).sub_const (c / 3))))).neg
    rw [hY]
    refine h1.congr_deriv ?_
    have hl := secant_slope_mul_difference L hz
    have hSecantEq := secant_addition_x L c hw z hz
    have e1 := L.derivWeierstrassP_sq z hz.1
    have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
    have hNonzero : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
      sub_ne_zero.mpr hz.2.2
    simp only [Pi.sub_apply]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hNonzero)
    linear_combination (-(2 * secantSlope L w z * (PeriodPair.weierstrassP L z -
      PeriodPair.weierstrassP L (w - z)) - PeriodPair.derivWeierstrassP L z -
        PeriodPair.derivWeierstrassP L (w - z))) * hl + e1 - e2 +
      4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) ^ 2 * hSecantEq
  obtain ⟨K, hK⟩ := (secant_domain_open L w).exists_is_const_of_deriv_eq_zero
    (preconnected_of_countable_compl (secant_domain_compl_countable L hw))
    (fun z hz => (hYDerivZero z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hYDerivZero z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hWpCont := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hDerivCont2 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (analytic_at_weierstrass_p_sub L hw0).continuousAt
  have hCont14 := (analytic_at_deriv_weierstrass_p_sub L hw0).continuousAt
  obtain ⟨nu, hNuDef4⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have hNuCont : ContinuousAt nu 0 := by rw [hNuDef4]; exact secant_remainder_continuous_zero L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -(L.derivWeierstrassPExcept 0 t / 2 +
      t * nu t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) -
      ((PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t +
        t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) *
          (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)) +
        (L.derivWeierstrassPExcept 0 t - PeriodPair.derivWeierstrassP L (w - t)) / 2) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) := ⟨_, rfl⟩
  have hYEqE : ∀ z ∈ secantDomain L w, Y z = E z := by
    intro z hz
    have hZNe2 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hY, hE, hNuDef4]
    exact secant_y_pole_cancellation c z (secantSlope L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z)
      (PeriodPair.weierstrassP L w) hZNe2
      (sub_ne_zero.mpr hz.2.2) (weierstrass_p_split_zero L z) (deriv_weierstrass_p_split_zero L z) (secant_slope_mul_difference L hz)
  have := secant_nhds_zero_ne_bot L hw
  have hg0 := has_deriv_at_weierstrass_p_sub L (w := w) (z := 0) hw0
  have exists_automorphy_factor := (hasDerivAt_iff_tendsto_slope_zero.mp hg0).neg
  have hS : Tendsto (fun t => (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t)
      (𝓝[secantDomain L w] 0) (𝓝 (PeriodPair.derivWeierstrassP L w)) := by
    have e : ∀ t : ℂ, -(t⁻¹ • (PeriodPair.weierstrassP L (w - (0 + t)) -
        PeriodPair.weierstrassP L (w - 0))) =
        (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t := by
      intro t
      simp only [smul_eq_mul, zero_add, sub_zero]
      ring
    have h3 := exists_automorphy_factor.congr e
    rw [neg_neg, sub_zero] at h3
    exact h3.mono_left (secant_nhds_le_punctured L w)
  have tid : Tendsto (fun t : ℂ => t) (𝓝[secantDomain L w] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hLimFirst := tendsto_within_zero_of_continuous (s := secantDomain L w) hWpCont
  have hLimSecond := tendsto_within_zero_of_continuous (s := secantDomain L w) hDerivCont2
  have hLimPc := tendsto_within_zero_of_continuous (s := secantDomain L w) hPc
  have hLimFourth := tendsto_within_zero_of_continuous (s := secantDomain L w) hCont14
  have hLimFifth := tendsto_within_zero_of_continuous (s := secantDomain L w) hNuCont
  have hConstTendsto : Tendsto (fun _ : ℂ => PeriodPair.weierstrassP L w) (𝓝[secantDomain L w] 0)
      (𝓝 (PeriodPair.weierstrassP L w)) := tendsto_const_nhds
  have hTendstoSum := (tendsto_const_nhds (x := (1 : ℂ))).add ((tid.pow 2).mul (hLimFirst.sub hLimPc))
  have hDenomNe11 : (1 : ℂ) + 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  have hlim := ((((hLimSecond.div_const 2).add ((tid.mul hLimFifth).mul (hConstTendsto.sub hLimFirst))).sub
    (((hS.add ((tid.mul (hConstTendsto.sub hLimFirst)).mul (hLimFirst.sub hLimPc))).add ((hLimSecond.sub hLimFourth).div_const 2)).div
      hTendstoSum hDenomNe11))).neg
  have h2 : Tendsto E (𝓝[secantDomain L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← hYEqE z hz, hK z hz])
  rw [hE] at h2
  have hWitness := tendsto_nhds_unique h2 hlim
  have hKEq5 : K = PeriodPair.derivWeierstrassP L w / 2 := by
    rw [hWitness]
    simp
    try ring
  intro z hz
  have := hK z hz
  rw [hY] at this
  exact this.trans hKEq5

theorem exists_outside_countable {S : Set ℂ} (h : S.Countable) : ∃ t, t ∉ S := by
  obtain ⟨t, ht⟩ := nonempty_of_countable_compl (V := Sᶜ) (by simpa using h)
  exact ⟨t, ht⟩

theorem affine_point_eq_of_coords_eq {W : WeierstrassCurve ℂ} {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst hx
  subst hy
  rfl

theorem uniformization_add_on_secant_domain (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) {z : ℂ}
    (hz : z ∈ secantDomain L w) :
    CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) z + CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) (w - z) =
      CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) w := by
  have hX := secant_addition_x L c hw z hz
  have hY := secant_addition_y L c hw z hz
  rw [uniformization_eq_affine_of_off_lattice L c hz.1, uniformization_eq_affine_of_off_lattice L c hz.2.1, uniformization_eq_affine_of_off_lattice L c hw]
  have hNonzero : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hx : CyclicIsogenyBounds.PeriodMethod.U.hxPowPos L c z ≠ CyclicIsogenyBounds.PeriodMethod.U.hxPowPos L c (w - z) := by
    simp only [CyclicIsogenyBounds.PeriodMethod.U.hxPowPos]
    intro e
    exact hNonzero (by linear_combination e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have exists_automorphy_factor : (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c).toAffine.slope (CyclicIsogenyBounds.PeriodMethod.U.hxPowPos L c z) (CyclicIsogenyBounds.PeriodMethod.U.hxPowPos L c (w - z))
      (CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2 L z) (CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2 L (w - z)) = secantSlope L w z := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx' : CyclicIsogenyBounds.PeriodMethod.U.hxPowPos L c z - CyclicIsogenyBounds.PeriodMethod.U.hxPowPos L c (w - z) ≠ 0 := sub_ne_zero.mpr hx
    unfold secantSlope
    rw [div_eq_div_iff hx' (mul_ne_zero two_ne_zero hNonzero)]
    simp only [CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2]
    ring
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  rw [exists_automorphy_factor]
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve, CyclicIsogenyBounds.PeriodMethod.U.hxPowPos]
    linear_combination hX
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve,
      CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2]
    linear_combination hY - secantSlope L w z * hX

theorem uniformization_add_period (L : PeriodPair) (c z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) (z + l) =
      CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) z := by
  by_cases hz : z ∈ L.lattice
  · rw [uniformization_zero_of_mem_lattice L c hz, uniformization_zero_of_mem_lattice L c (L.lattice.add_mem hz hl)]
  · have hShiftNotMem : z + l ∉ L.lattice := fun h => hz ((add_period_mem_lattice_iff L hl).mp h)
    rw [uniformization_eq_affine_of_off_lattice L c hz, uniformization_eq_affine_of_off_lattice L c hShiftNotMem]
    simp only [CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2, weierstrass_p_add_period L z hl, deriv_weierstrass_p_add_period L z hl]

theorem uniformization_neg (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) (-z) =
      -CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) z := by
  have hnz : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  rw [uniformization_eq_affine_of_off_lattice L c hnz, uniformization_eq_affine_of_off_lattice L c hz, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2,
    WeierstrassCurve.Affine.negY, CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve, PeriodPair.weierstrassP_neg,
    PeriodPair.derivWeierstrassP_neg]
  refine ⟨trivial, ?_⟩
  ring

theorem uniformization_add_sub (L : PeriodPair) (c w z : ℂ) (hw : w ∉ L.lattice) :
    CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) z + CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) (w - z) =
      CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) w := by
  by_cases hz : z ∈ L.lattice
  · rw [uniformization_zero_of_mem_lattice L c hz, zero_add, sub_eq_add_neg, uniformization_add_period L c w (L.lattice.neg_mem hz)]
  by_cases hwz : w - z ∈ L.lattice
  · rw [uniformization_zero_of_mem_lattice L c hwz, add_zero]
    have e : z = w + -(w - z) := by ring
    rw [e, uniformization_add_period L c w (L.lattice.neg_mem hwz)]
  have hLatticeAux := secant_domain_compl_countable L hwz
  have hTranslateCountable : {t : ℂ | z + t ∈ L.lattice}.Countable := by
    refine ((period_lattice_countable2 L).image (fun l => l - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  have hExceptionalSet : {t : ℂ | t ∈ (L.lattice : Set ℂ)ᶜ ∧
      PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L z = 0}.Countable := by
    obtain ⟨p, hp, hpne⟩ := exists_weierstrass_p_ne L (PeriodPair.weierstrassP L z)
    exact analytic_zero_set_countable (countable_compl_preconnected (period_lattice_countable2 L))
      (fun t ht => (L.analyticOnNhd_weierstrassP t ht).sub analyticAt_const) hp
      (sub_ne_zero.mpr hpne)
  have hComplCountable : {t : ℂ | z + t ∈ (secantDomain L w)ᶜ}.Countable := by
    refine ((secant_domain_compl_countable L hw).image (fun u => u - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  obtain ⟨t, ht⟩ := exists_outside_countable
    (((hLatticeAux.union (period_lattice_countable2 L)).union (hTranslateCountable.union hExceptionalSet)).union hComplCountable)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not, Set.mem_ofPred_eq,
    SetLike.mem_coe] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
  have g1 := uniformization_add_on_secant_domain L c hwz h1
  have g2 : z ∈ secantDomain L (z + t) := by
    refine ⟨hz, ?_, ?_⟩
    · rw [show z + t - z = t by ring]; exact h2
    · rw [show z + t - z = t by ring]
      intro e
      exact h4 ⟨h2, sub_eq_zero.mpr e.symm⟩
  have hUnifAdd := uniformization_add_on_secant_domain L c hw h5
  have hUnifAddAlt := uniformization_add_on_secant_domain L c h3 g2
  rw [show z + t - z = t by ring] at hUnifAddAlt
  rw [show w - (z + t) = w - z - t by ring] at hUnifAdd
  rw [← g1, ← add_assoc, hUnifAddAlt, hUnifAdd]

theorem uniformization_add (L : PeriodPair) (c a b : ℂ) :
    CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) (a + b) =
      CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) a + CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) b := by
  by_cases hab : a + b ∈ L.lattice
  · rw [uniformization_zero_of_mem_lattice L c hab]
    by_cases ha : a ∈ L.lattice
    · have hb : b ∈ L.lattice := by
        have := L.lattice.sub_mem hab ha
        rwa [add_sub_cancel_left] at this
      rw [uniformization_zero_of_mem_lattice L c ha, uniformization_zero_of_mem_lattice L c hb, add_zero]
    · have hb : b = -a + (a + b) := by ring
      rw [hb, uniformization_add_period L c (-a) hab,     uniformization_neg L c ha, add_neg_cancel]
  · have := uniformization_add_sub L c (a + b) a hab
    rw [show a + b - a = b by ring] at this
    exact this.symm

theorem uniformization_zero_iff_mem_lattice (L : PeriodPair) (c z : ℂ) :
    CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c) z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => ?_, uniformization_zero_of_mem_lattice L c⟩
  by_contra hz
  rw [uniformization_eq_affine_of_off_lattice L c hz] at h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

theorem uniformization_surjective (L : PeriodPair) (c : ℂ) :
    Function.Surjective (CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L c (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L c)) := by
  intro P0
  rcases P0 with _ | ⟨x0, hyPos, h0⟩
  · exact ⟨0, uniformization_zero_of_mem_lattice L c (Submodule.zero_mem _)⟩
  · obtain ⟨z, hz, hPz⟩ := exists_weierstrass_p_preimage L (x0 + c / 3)
    have hx : CyclicIsogenyBounds.PeriodMethod.U.hxPowPos L c z = x0 := by simp [CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, hPz]
    have e1 := (uniformization_nonsingular L c hz).1
    have e0 := h0.1
    rw [WeierstrassCurve.Affine.equation_iff'] at e1 e0
    rw [hx] at e1
    simp only [CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve] at e1 e0
    have hy : (CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2 L z - hyPos) * (CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2 L z + hyPos) = 0 := by
      linear_combination e1 - e0
    rcases mul_eq_zero.mp hy with h | h
    · refine ⟨z, ?_⟩
      rw [uniformization_eq_affine_of_off_lattice L c hz]
      exact affine_point_eq_of_coords_eq hx (sub_eq_zero.mp h)
    · refine ⟨-z, ?_⟩
      rw [uniformization_neg L c hz, uniformization_eq_affine_of_off_lattice L c hz, WeierstrassCurve.Affine.Point.neg_some]
      refine affine_point_eq_of_coords_eq hx ?_
      simp only [WeierstrassCurve.Affine.negY, CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve]
      linear_combination -h

theorem sub_mem_lattice_of_p_and_deriv_eq (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b)
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b) :
    a - b ∈ L.lattice := by
  have heq : CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L 0 (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L 0) a =
      CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L 0 (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L 0) b := by
    rw [uniformization_eq_affine_of_off_lattice L 0 ha, uniformization_eq_affine_of_off_lattice L 0 hb]
    simp only [CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2, hP, hD]
  have h1 := uniformization_add L 0 a (-b)
  rw [uniformization_neg L 0 hb, ← heq, add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (uniformization_zero_iff_mem_lattice L 0 (a - b)).mp h1

end

end CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization

namespace CyclicIsogenyBounds.PeriodMethod

theorem weierstrass_pair_injective_mod_lattice : CyclicIsogenyBounds.PeriodMethod.U.WeierstrassPairInjectiveModLattice2 := fun L a b ha hb hP hD =>
  WeierstrassUniformization.sub_mem_lattice_of_p_and_deriv_eq L a b ha hb hP hD

theorem uniformization_add_sub_formula : CyclicIsogenyBounds.PeriodMethod.U.UniformizationAdditionOffLattice := fun L c w z hw => WeierstrassUniformization.uniformization_add_sub L c w z hw

theorem uniformization_additive : CyclicIsogenyBounds.PeriodMethod.U.UniformizationAdditivity := fun L c a b => WeierstrassUniformization.uniformization_add L c a b

theorem weierstrass_p_surjective_off_lattice : CyclicIsogenyBounds.PeriodMethod.U.WeierstrassPSurjectivity := fun L x0 => WeierstrassUniformization.exists_weierstrass_p_preimage L x0

theorem uniformization_group_properties : CyclicIsogenyBounds.PeriodMethod.U.MatrixInvDetDerivative := fun L c =>
  ⟨WeierstrassUniformization.uniformization_add L c, WeierstrassUniformization.uniformization_zero_iff_mem_lattice L c, WeierstrassUniformization.uniformization_surjective L c⟩

end CyclicIsogenyBounds.PeriodMethod
