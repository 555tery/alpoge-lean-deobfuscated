/- Reading edition
Proves the Weierstrass ℘ function of a lattice attains every complex value, and that equal
values at nonlattice points force z − w or z + w into the lattice, via the differential
equation and analytic continuation.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

@[expose] public section

namespace ArithmeticResults

open Filter Topology

variable (L : PeriodPair)

private lemma lattice_countable : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp L.latticeEquivProd.injective.countable

private lemma isPreconnected_compl_of_countable {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected sᶜ :=
  (hs.isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isPreconnected

private lemma translated_lattice_countable (z : ℂ) :
    {u : ℂ | z + u ∈ L.lattice}.Countable :=
  ((lattice_countable L).preimage_of_injOn (add_right_injective z).injOn :)

private lemma isOpen_lattice_compl : IsOpen ((L.lattice : Set ℂ)ᶜ) :=
  L.isClosed_lattice.isOpen_compl

private lemma has_deriv_at_weierstrass_p {v : ℂ} (hWitness : v ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP v) v := by
  have := ((L.differentiableOn_weierstrassP v hWitness).differentiableAt
    ((isOpen_lattice_compl L).mem_nhds hWitness)).hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

private lemma differentiableAt_derivWeierstrassP {v : ℂ} (hWitness : v ∉ L.lattice) :
    DifferentiableAt ℂ L.derivWeierstrassP v :=
  (L.differentiableOn_derivWeierstrassP v hWitness).differentiableAt
    ((isOpen_lattice_compl L).mem_nhds hWitness)

private lemma derivWeierstrassP_mul_ode_eq_zero {v : ℂ} (hWitness : v ∉ L.lattice) :
    L.derivWeierstrassP v * (deriv L.derivWeierstrassP v - (6 * L.weierstrassP v ^ 2 - L.g₂ / 2))
      = 0 := by
  have h1 : HasDerivAt (fun u => L.derivWeierstrassP u ^ 2)
      (((2 : ℕ) : ℂ) * L.derivWeierstrassP v ^ (2 - 1) * deriv L.derivWeierstrassP v) v :=
    ((differentiableAt_derivWeierstrassP L) hWitness).hasDerivAt.pow 2
  have hP := (has_deriv_at_weierstrass_p L) hWitness
  have h2 : HasDerivAt (fun u => 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)
      (4 * (((3 : ℕ) : ℂ) * L.weierstrassP v ^ (3 - 1) * L.derivWeierstrassP v)
        - L.g₂ * L.derivWeierstrassP v) v :=
    (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
  have heq : (fun u => L.derivWeierstrassP u ^ 2) =ᶠ[𝓝 v]
      (fun u => 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃) := by
    filter_upwards [(isOpen_lattice_compl L).mem_nhds hWitness] with u hu
    exact L.derivWeierstrassP_sq u hu
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  push_cast at this
  linear_combination (1 / 2 : ℂ) * this

private lemma weierstrassP_not_constant (a : ℂ) :
    ¬ ∀ x ∉ L.lattice, L.weierstrassP x = a := by
  intro h
  have hEventuallyEq14 : L.weierstrassP =ᶠ[𝓝[≠] 0] fun _ => a := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with u hu hu'
    exact h u (fun hl => hu' ⟨hl, hu⟩)
  have h2 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr hEventuallyEq14] at h2
  have h3 := (analyticAt_const (v := a) (x := (0 : ℂ))).meromorphicOrderAt_nonneg
  rw [h2] at h3
  exact absurd h3 (by decide)

private lemma derivWeierstrassP_not_eventually_zero {v : ℂ} (hWitness : v ∉ L.lattice) :
    ¬ L.derivWeierstrassP =ᶠ[𝓝 v] 0 := by
  intro h
  have hz := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_compl_of_countable (lattice_countable L)) hWitness h
  obtain ⟨a, ha⟩ := (isOpen_lattice_compl L).exists_is_const_of_deriv_eq_zero
    (isPreconnected_compl_of_countable (lattice_countable L)) L.differentiableOn_weierstrassP
    (by rw [PeriodPair.deriv_weierstrassP]; exact hz)
  exact (weierstrassP_not_constant L) a ha

private lemma deriv_derivWeierstrassP_eq {v : ℂ} (hWitness : v ∉ L.lattice) :
    deriv L.derivWeierstrassP v = 6 * L.weierstrassP v ^ 2 - L.g₂ / 2 := by
  set E : ℂ → ℂ := fun u => deriv L.derivWeierstrassP u - (6 * L.weierstrassP u ^ 2 - L.g₂ / 2)
  have hE : AnalyticAt ℂ E v := by
    have h1 : AnalyticAt ℂ (deriv L.derivWeierstrassP) v :=
      (L.analyticOnNhd_derivWeierstrassP v hWitness).deriv
    have h2 := L.analyticOnNhd_weierstrassP v hWitness
    fun_prop
  have hD := L.analyticOnNhd_derivWeierstrassP v hWitness
  have htop : analyticOrderAt (L.derivWeierstrassP * E) v = ⊤ := by
    rw [analyticOrderAt_eq_top]
    filter_upwards [(isOpen_lattice_compl L).mem_nhds hWitness] with u hu
    exact (derivWeierstrassP_mul_ode_eq_zero L) hu
  rw [analyticOrderAt_mul hD hE, ENat.add_eq_top] at htop
  rcases htop with h | h
  · exact absurd (analyticOrderAt_eq_top.mp h) ((derivWeierstrassP_not_eventually_zero L) hWitness)
  · exact sub_eq_zero.mp (analyticOrderAt_eq_top.mp h).self_of_nhds

private lemma analyticAt_weierstrassP_shift {z u : ℂ} (hu : z + u ∉ L.lattice) :
    AnalyticAt ℂ (fun v => L.weierstrassP (z + v)) u :=
  (L.analyticOnNhd_weierstrassP (z + u) hu).comp (by fun_prop : AnalyticAt ℂ (fun v => z + v) u)

private lemma analyticAt_derivWeierstrassP_shift {z u : ℂ} (hu : z + u ∉ L.lattice) :
    AnalyticAt ℂ (fun v => L.derivWeierstrassP (z + v)) u :=
  (L.analyticOnNhd_derivWeierstrassP (z + u) hu).comp
    (by fun_prop : AnalyticAt ℂ (fun v => z + v) u)

private lemma deriv_weierstrassP_shift_diff {z w u : ℂ} (hz : z + u ∉ L.lattice)
    (hw : w + u ∉ L.lattice) :
    deriv (fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v)) u =
      L.derivWeierstrassP (z + u) - L.derivWeierstrassP (w + u) := by
  rw [deriv_fun_sub (analyticAt_weierstrassP_shift L hz).differentiableAt
    (analyticAt_weierstrassP_shift L hw).differentiableAt, deriv_comp_const_add,
    deriv_comp_const_add, PeriodPair.deriv_weierstrassP]

private lemma weierstrassP_shift_diff_eventually_zero {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : L.weierstrassP z = L.weierstrassP w)
    (hD : L.derivWeierstrassP z = L.derivWeierstrassP w) :
    (fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v)) =ᶠ[𝓝 0] 0 := by
  set d : ℂ → ℂ := fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v) with hd
  set s : ℂ → ℂ := fun v => 6 * (L.weierstrassP (z + v) + L.weierstrassP (w + v))
  have hU : ∀ᶠ u in 𝓝 (0 : ℂ), z + u ∉ L.lattice ∧ w + u ∉ L.lattice := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), z + u ∉ L.lattice :=
      ((isOpen_lattice_compl L).preimage (by fun_prop : Continuous fun u : ℂ => z + u)).mem_nhds
        (by simpa using hz)
    have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), w + u ∉ L.lattice :=
      ((isOpen_lattice_compl L).preimage (by fun_prop : Continuous fun u : ℂ => w + u)).mem_nhds
        (by simpa using hw)
    exact h1.and h2
  have hZero : z + 0 ∉ L.lattice := by simpa using hz
  have hw0 : w + 0 ∉ L.lattice := by simpa using hw
  have hdAnalytic : AnalyticAt ℂ d 0 :=
    (analyticAt_weierstrassP_shift L hZero).sub (analyticAt_weierstrassP_shift L hw0)
  have hsA : AnalyticAt ℂ s 0 := by
    have := analyticAt_weierstrassP_shift L hZero
    have := analyticAt_weierstrassP_shift L hw0
    fun_prop
  have hDiffAux5 : deriv (deriv d) =ᶠ[𝓝 0] s * d := by
    filter_upwards [hU.eventually_nhds] with u hu
    obtain ⟨hzu, hwu⟩ := hu.self_of_nhds
    have hloc : deriv d =ᶠ[𝓝 u]
        fun v => L.derivWeierstrassP (z + v) - L.derivWeierstrassP (w + v) := by
      filter_upwards [hu] with v hWitness
      exact deriv_weierstrassP_shift_diff L hWitness.1 hWitness.2
    rw [hloc.deriv_eq, deriv_fun_sub (analyticAt_derivWeierstrassP_shift L hzu).differentiableAt
      (analyticAt_derivWeierstrassP_shift L hwu).differentiableAt, deriv_comp_const_add,
      deriv_comp_const_add, deriv_derivWeierstrassP_eq L hzu, deriv_derivWeierstrassP_eq L hwu]
    simp only [Pi.mul_apply, s, hd]
    ring
  have imported_bound_spec : ∀ n : ℕ, iteratedDeriv n d 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [hd, hP]
      | 1, _ =>
        rw [iteratedDeriv_one, hd, deriv_weierstrassP_shift_diff L hZero hw0]
        simp [hD]
      | m + 2, ih =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ', hDiffAux5.iteratedDeriv_eq]
        have hle : ((m + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt d 0 :=
          (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hdAnalytic).mpr ih
        have hle' : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (s * d) 0 := by
          rw [analyticOrderAt_mul hsA hdAnalytic]
          exact le_trans (by exact_mod_cast (by omega : m + 1 ≤ m + 2)) (hle.trans le_add_self)
        exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hsA.mul hdAnalytic)).mp hle' m
          (by omega)
  have htop : analyticOrderAt d 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro m
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hdAnalytic).mpr fun i _ => imported_bound_spec i
  exact analyticOrderAt_eq_top.mp htop

private lemma sub_mem_lattice_of_eq_values {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : L.weierstrassP z = L.weierstrassP w)
    (hD : L.derivWeierstrassP z = L.derivWeierstrassP w) : z - w ∈ L.lattice := by
  by_contra hzw
  set d : ℂ → ℂ := fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v) with hd
  set U : Set ℂ := ({u : ℂ | z + u ∈ L.lattice} ∪ {u : ℂ | w + u ∈ L.lattice})ᶜ with hUDef2
  have hUc : IsPreconnected U :=
    isPreconnected_compl_of_countable ((translated_lattice_countable L z).union (translated_lattice_countable L w))
  have hZeroMem9 : (0 : ℂ) ∈ U := by simp [hUDef2, hz, hw]
  have hdAnalytic : AnalyticOnNhd ℂ d U := by
    intro u hu
    simp only [hUDef2, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hu
    exact (analyticAt_weierstrassP_shift L hu.1).sub (analyticAt_weierstrassP_shift L hu.2)
  have hExpandEq := hdAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hZeroMem9
    (weierstrassP_shift_diff_eventually_zero L hz hw hP hD)
  have hwz : w - z + 0 ∉ L.lattice := by
    rw [add_zero]
    intro h
    exact hzw (by simpa using neg_mem h)
  have hEventuallyEq14 : L.weierstrassP =ᶠ[𝓝[≠] 0] fun v => L.weierstrassP (w - z + v) := by
    have hApproxDist : ∀ᶠ v in 𝓝 (0 : ℂ), w - z + v ∉ L.lattice :=
      ((isOpen_lattice_compl L).preimage
        (by fun_prop : Continuous fun v : ℂ => w - z + v)).mem_nhds hwz
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      mem_nhdsWithin_of_mem_nhds hApproxDist] with v hWitness hv' hv''
    have hFactorEq13 : v ∉ L.lattice := fun hl => hv' ⟨hl, hWitness⟩
    have hmem : v - z ∈ U := by
      simp only [hUDef2, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or]
      refine ⟨by simpa using hFactorEq13, ?_⟩
      have : w + (v - z) = w - z + v := by ring
      rw [this]; exact hv''
    have := hExpandEq hmem
    simp only [hd, Pi.zero_apply, sub_eq_zero] at this
    have e1 : z + (v - z) = v := by ring
    have e2 : w + (v - z) = w - z + v := by ring
    rwa [e1, e2] at this
  have h2 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr hEventuallyEq14] at h2
  have h3 := (analyticAt_weierstrassP_shift L hwz).meromorphicOrderAt_nonneg
  rw [h2] at h3
  exact absurd h3 (by decide)

private lemma weierstrassP_surjective (x : ℂ) : ∃ z ∉ L.lattice, L.weierstrassP z = x := by
  by_contra hNonzero
  push Not at hNonzero
  set g : ℂ → ℂ := (L.weierstrassP + fun _ => -x)⁻¹ with hg
  set F : ℂ → ℂ := ((L.lattice : Set ℂ)ᶜ).indicator g with hF
  have hgEq : ∀ v, g v = (L.weierstrassP v - x)⁻¹ := fun v => by
    simp [hg, sub_eq_add_neg]
  have hA : ∀ u, AnalyticAt ℂ F u := by
    intro u
    by_cases hu : u ∈ L.lattice
    · refine AnalyticAt.of_meromorphicOrderAt_pos ?_ (by simp [hF, hu])
      have hEventuallyEq14 : F =ᶠ[𝓝[≠] u] g := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds u)] with v hWitness hv'
        exact Set.indicator_of_mem
          (show v ∈ (L.lattice : Set ℂ)ᶜ from fun hl => hv' ⟨hl, hWitness⟩) g
      rw [meromorphicOrderAt_congr hEventuallyEq14, hg, meromorphicOrderAt_inv,
        meromorphicOrderAt_add_eq_left_of_lt (by fun_prop), L.order_weierstrassP u hu]
      · decide
      · rw [L.order_weierstrassP u hu]
        classical
        rw [meromorphicOrderAt_const]
        split_ifs <;> decide
    · have hne' : L.weierstrassP u - x ≠ 0 := sub_ne_zero.mpr (hNonzero u hu)
      have hAg : AnalyticAt ℂ g u := by
        have h1 := (L.analyticOnNhd_weierstrassP u hu).sub (analyticAt_const (v := x))
        exact (h1.inv hne').congr (Eventually.of_forall fun v => (hgEq v).symm)
      refine hAg.congr ?_
      filter_upwards [(isOpen_lattice_compl L).mem_nhds hu] with v hWitness
      exact (Set.indicator_of_mem hWitness g).symm
  have hdiff : Differentiable ℂ F := fun u => (hA u).differentiableAt
  have hper : ∀ z w, w ∈ L.lattice → F (z + w) = F z := by
    intro z w hw
    have hiff : z + w ∈ L.lattice ↔ z ∈ L.lattice :=
      L.lattice.toAddSubgroup.add_mem_cancel_right hw
    by_cases hz : z ∈ L.lattice
    · simp [hF, hz, hiff.mpr hz]
    · have hzw : z + w ∉ L.lattice := fun h => hz (hiff.mp h)
      rw [hF, Set.indicator_of_mem hzw, Set.indicator_of_mem hz, hgEq, hgEq,
        show z + w = z + ((⟨w, hw⟩ : L.lattice) : ℂ) from rfl, L.weierstrassP_add_coe]
  have hbdd := (IsZLattice.isCompact_range_of_periodic L.lattice F hdiff.continuous hper).isBounded
  have hconst := hdiff.apply_eq_apply_of_bounded hbdd (L.ω₁ / 2) 0
  have h0 : F 0 = 0 := by simp [hF, zero_mem]
  have hHalf2 := L.ω₁_div_two_notMem_lattice
  rw [h0, hF, Set.indicator_of_mem hHalf2, hgEq] at hconst
  exact inv_ne_zero (sub_ne_zero.mpr (hNonzero _ hHalf2)) hconst

theorem weierstrassP_surjective_and_fibers : WeierstrassPFiberDescription := by
  intro L
  refine ⟨weierstrassP_surjective L, fun z hz w hw hP => ?_⟩
  have hsq : L.derivWeierstrassP z ^ 2 = L.derivWeierstrassP w ^ 2 := by
    rw [L.derivWeierstrassP_sq z hz, L.derivWeierstrassP_sq w hw, hP]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hD | hD
  · exact Or.inl (sub_mem_lattice_of_eq_values L hz hw hP hD)
  · right
    have hw' : -w ∉ L.lattice := fun h => hw (by simpa using neg_mem h)
    have := sub_mem_lattice_of_eq_values L hz hw' (by rw [hP, PeriodPair.weierstrassP_neg])
      (by rw [hD, PeriodPair.derivWeierstrassP_neg])
    simpa using this

end ArithmeticResults
