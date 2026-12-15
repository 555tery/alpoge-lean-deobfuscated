/- Reading edition
Combines meromorphic order calculations and half-period expansions to identify the product
of four translates of the Weierstrass derivative with the lattice discriminant.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

open Filter Topology

variable {L : PeriodPair}

private theorem cubic_root_derivative_product {g₂ g₃ e₁ e₂ e₃ : ℂ}
    (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0) (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0)
    (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    -2 * (6 * e₁ ^ 2 - g₂ / 2) * (6 * e₂ ^ 2 - g₂ / 2) * (6 * e₃ ^ 2 - g₂ / 2) =
      g₂ ^ 3 - 27 * g₃ ^ 2 := by
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have h : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₂
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₂)
  have hgTwo2 : g₂ = 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) := by
    have h : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₃
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₃)
  have heThreeEq : e₃ = -e₁ - e₂ := by
    have h : (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination (hgTwo2 - hg₂) / 4
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₂₃)
  have hg₃ : g₃ = 4 * e₁ * e₂ * e₃ := by linear_combination -h₁ - e₁ * hg₂ - 4 * e₁ * e₂ * heThreeEq
  subst hg₃ hg₂ heThreeEq
  ring

private def IsNontrivialHalfPeriod (L : PeriodPair) (t : ℂ) : Prop := t ∉ L.lattice ∧ 2 * t ∈ L.lattice

private theorem IsNontrivialHalfPeriod.neg2 {t : ℂ} (ht : IsNontrivialHalfPeriod L t) : IsNontrivialHalfPeriod L (-t) :=
  ⟨fun h ↦ ht.1 (by simpa using neg_mem h), by simpa using neg_mem ht.2⟩

private theorem IsNontrivialHalfPeriod.sub2 {s t : ℂ} (hs : IsNontrivialHalfPeriod L s) (ht : IsNontrivialHalfPeriod L t)
    (hst : IsNontrivialHalfPeriod L (s + t)) : IsNontrivialHalfPeriod L (s - t) := by
  refine ⟨fun h ↦ hst.1 ?_, ?_⟩
  · rw [show s + t = s - t + 2 * t by ring]
    exact add_mem h ht.2
  · rw [show 2 * (s - t) = 2 * s - 2 * t by ring]
    exact sub_mem hs.2 ht.2

private theorem deriv_wp_add_lattice {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

private theorem deriv_wp_order_nonneg_off_lattice (hD : DerivWeierstrassPOrderDescription) {w : ℂ} (hw : w ∉ L.lattice) :
    0 ≤ meromorphicOrderAt L.derivWeierstrassP w := by
  by_cases h2 : 2 * w ∈ L.lattice
  · rw [(hD L w).2.1 hw h2]
    exact zero_le_one
  · exact ((hD L w).2.2 h2).ge

private theorem deriv_wp_order_lattice_add_half (hD : DerivWeierstrassPOrderDescription) {w t u : ℂ} (hw : w ∈ L.lattice)
    (ht : IsNontrivialHalfPeriod L t) (hu : u = w + t) : meromorphicOrderAt L.derivWeierstrassP u = 1 := by
  subst hu
  refine (hD L (w + t)).2.1 (fun h ↦ ht.1 (by simpa using sub_mem h hw)) ?_
  rw [mul_add, two_mul w]
  exact add_mem (add_mem hw hw) ht.2

private noncomputable def halfPeriodDerivativeProduct (L : PeriodPair) (a b z : ℂ) : ℂ :=
  L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
    L.derivWeierstrassP (z + (a + b))

private theorem meromorphic_at_shifted_deriv_wp (a x : ℂ) :
    MeromorphicAt (fun z ↦ L.derivWeierstrassP (z + a)) x :=
  meromorphicAt_fun_comp_add_const_iff_meromorphicAt.2 (L.meromorphic_derivWeierstrassP _)

private theorem meromorphic_half_period_product (a b : ℂ) :
    Meromorphic (halfPeriodDerivativeProduct L a b) := fun x ↦
  (((L.meromorphic_derivWeierstrassP x).mul (meromorphic_at_shifted_deriv_wp a x)).mul
    (meromorphic_at_shifted_deriv_wp b x)).mul (meromorphic_at_shifted_deriv_wp (a + b) x)

private theorem order_half_period_product (a b z : ℂ) :
    meromorphicOrderAt (halfPeriodDerivativeProduct L a b) z =
      meromorphicOrderAt L.derivWeierstrassP z + meromorphicOrderAt L.derivWeierstrassP (z + a) +
        meromorphicOrderAt L.derivWeierstrassP (z + b) +
          meromorphicOrderAt L.derivWeierstrassP (z + (a + b)) := by
  have hP := L.meromorphic_derivWeierstrassP z
  have hA := meromorphic_at_shifted_deriv_wp (L := L) a z
  have hB := meromorphic_at_shifted_deriv_wp (L := L) b z
  have hC := meromorphic_at_shifted_deriv_wp (L := L) (a + b) z
  rw [show halfPeriodDerivativeProduct L a b = L.derivWeierstrassP *
      (fun z ↦ L.derivWeierstrassP (z + a)) * (fun z ↦ L.derivWeierstrassP (z + b)) *
        (fun z ↦ L.derivWeierstrassP (z + (a + b))) from rfl,
    meromorphicOrderAt_mul ((hP.mul hA).mul hB) hC,
    meromorphicOrderAt_mul (hP.mul hA) hB, meromorphicOrderAt_mul hP hA,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]

private theorem half_period_product_order_nonneg (hD : DerivWeierstrassPOrderDescription) {a b : ℂ}
    (ha : IsNontrivialHalfPeriod L a) (hb : IsNontrivialHalfPeriod L b) (hab : IsNontrivialHalfPeriod L (a + b)) (z : ℂ) :
    0 ≤ meromorphicOrderAt (halfPeriodDerivativeProduct L a b) z := by
  have hba : IsNontrivialHalfPeriod L (b - a) := hb.sub2 ha (by rwa [add_comm])
  have hm (w : ℂ) (hw : w ∈ L.lattice) :
      meromorphicOrderAt L.derivWeierstrassP w = ((-3 : ℤ) : WithTop ℤ) := (hD L w).1 hw
  rw [order_half_period_product]
  by_cases h0 : z ∈ L.lattice
  · rw [hm z h0, deriv_wp_order_lattice_add_half hD h0 ha rfl, deriv_wp_order_lattice_add_half hD h0 hb rfl,
      deriv_wp_order_lattice_add_half hD h0 hab rfl]
    norm_cast
  by_cases h1 : z + a ∈ L.lattice
  · rw [hm _ h1, deriv_wp_order_lattice_add_half hD h1 ha.neg2 (by ring : z = z + a + -a),
      deriv_wp_order_lattice_add_half hD h1 hba (by ring : z + b = z + a + (b - a)),
      deriv_wp_order_lattice_add_half hD h1 hb (by ring : z + (a + b) = z + a + b)]
    norm_cast
  by_cases h2 : z + b ∈ L.lattice
  · rw [hm _ h2, deriv_wp_order_lattice_add_half hD h2 hb.neg2 (by ring : z = z + b + -b),
      deriv_wp_order_lattice_add_half hD h2 hba.neg2 (by ring : z + a = z + b + -(b - a)),
      deriv_wp_order_lattice_add_half hD h2 ha (by ring : z + (a + b) = z + b + a)]
    norm_cast
  by_cases h3 : z + (a + b) ∈ L.lattice
  · rw [hm _ h3, deriv_wp_order_lattice_add_half hD h3 hab.neg2 (by ring : z = z + (a + b) + -(a + b)),
      deriv_wp_order_lattice_add_half hD h3 hb.neg2 (by ring : z + a = z + (a + b) + -b),
      deriv_wp_order_lattice_add_half hD h3 ha.neg2 (by ring : z + b = z + (a + b) + -a)]
    norm_cast
  exact add_nonneg (add_nonneg (add_nonneg (deriv_wp_order_nonneg_off_lattice hD h0) (deriv_wp_order_nonneg_off_lattice hD h1))
    (deriv_wp_order_nonneg_off_lattice hD h2)) (deriv_wp_order_nonneg_off_lattice hD h3)

private theorem half_period_wp_cubic (hH : DiscriminantAndDerivativeZeros) {t : ℂ} (ht : IsNontrivialHalfPeriod L t) :
    4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃ = 0 := by
  have h := L.derivWeierstrassP_sq t ht.1
  rw [((hH L).2 t ht.1).2 ht.2] at h
  linear_combination -h

private theorem wp_ne_of_distinct_half_periods (hF : WeierstrassPFiberDescription) {s t : ℂ} (hs : IsNontrivialHalfPeriod L s)
    (ht : IsNontrivialHalfPeriod L t) (hst : s - t ∉ L.lattice) : L.weierstrassP s ≠ L.weierstrassP t := by
  intro h
  rcases (hF L).2 s hs.1 t ht.1 h with h | h
  · exact hst h
  · rw [show s - t = s + t - 2 * t by ring] at hst
    exact hst (sub_mem h ht.2)

private theorem tendsto_deriv_wp_half_period_ratio (hH : DiscriminantAndDerivativeZeros) (hP : WeierstrassDerivativeFormulas)
    {t : ℂ} (ht : IsNontrivialHalfPeriod L t) :
    Tendsto (fun u ↦ L.derivWeierstrassP (u + t) / u) (𝓝[≠] 0)
      (𝓝 (6 * L.weierstrassP t ^ 2 - L.g₂ / 2)) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1 (hP L t ht.1).2).congr fun u ↦ ?_
  rw [((hH L).2 t ht.1).2 ht.2, sub_zero, smul_eq_mul, add_comm t u, div_eq_inv_mul]

private theorem tendsto_half_period_product (hF : WeierstrassPFiberDescription) (hH : DiscriminantAndDerivativeZeros)
    (hP : WeierstrassDerivativeFormulas) (hDataZ : WeierstrassPoleLimits) {a b : ℂ} (ha : IsNontrivialHalfPeriod L a)
    (hb : IsNontrivialHalfPeriod L b) (hab : IsNontrivialHalfPeriod L (a + b)) :
    Tendsto (halfPeriodDerivativeProduct L a b) (𝓝[≠] 0) (𝓝 (latticeDiscriminant2 L)) := by
  have hΔ := cubic_root_derivative_product (half_period_wp_cubic hH ha)
    (half_period_wp_cubic hH hb) (half_period_wp_cubic hH hab)
    (wp_ne_of_distinct_half_periods hF ha hb (by simpa using (hb.sub2 ha (by rwa [add_comm])).neg2.1))
    (wp_ne_of_distinct_half_periods hF ha hab (by simpa using hb.neg2.1))
    (wp_ne_of_distinct_half_periods hF hb hab (by simpa using ha.neg2.1))
  have h := ((((hDataZ L).2.mul (tendsto_deriv_wp_half_period_ratio hH hP ha)).mul
    (tendsto_deriv_wp_half_period_ratio hH hP hb)).mul (tendsto_deriv_wp_half_period_ratio hH hP hab))
  rw [hΔ] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [halfPeriodDerivativeProduct]
  field_simp [Set.mem_compl_singleton_iff.1 hu]

theorem half_period_product_of_analytic_inputs : AnalyticDataToHalfPeriodProduct := by
  intro hF hH hP hDataZ hvProp hD L a b haAux6 hb2 ha hb hab z hz
  have hA : IsNontrivialHalfPeriod L a := ⟨ha, haAux6⟩
  have hB : IsNontrivialHalfPeriod L b := ⟨hb, hb2⟩
  have hAB : IsNontrivialHalfPeriod L (a + b) := ⟨hab, by rw [mul_add]; exact add_mem haAux6 hb2⟩
  obtain ⟨c, hc⟩ := hvProp L (halfPeriodDerivativeProduct L a b) (fun _ ↦ 1)
    (meromorphic_half_period_product a b) (Meromorphic.const 1)
    (fun l hl w ↦ by
      simp only [halfPeriodDerivativeProduct, add_right_comm w l, deriv_wp_add_lattice hl])
    (fun _ _ _ ↦ rfl) (fun _ ↦ by simp [meromorphicOrderAt_const])
    (fun w ↦ by
      simpa [meromorphicOrderAt_const] using
        half_period_product_order_nonneg hD hA hB hAB w)
  have hc' (w : ℂ) : Tendsto (halfPeriodDerivativeProduct L a b) (𝓝[≠] w) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc w] with u hu
    simp [hu]
  have hZero : z ∉ L.lattice := fun h ↦ hz (by rw [two_mul]; exact add_mem h h)
  have hnot (t : ℂ) (ht : 2 * t ∈ L.lattice) : z + t ∉ L.lattice := fun h ↦ hz (by
    rw [show 2 * z = 2 * (z + t) - 2 * t by ring, two_mul (z + t)]
    exact sub_mem (add_mem h h) ht)
  have hcont (t : ℂ) (ht : 2 * t ∈ L.lattice) :
      ContinuousAt (fun u ↦ L.derivWeierstrassP (u + t)) z :=
    (L.analyticOnNhd_derivWeierstrassP _ (hnot t ht)).continuousAt.comp_of_eq
      (continuousAt_id.add continuousAt_const : ContinuousAt (· + t) z) rfl
  have hf : ContinuousAt (halfPeriodDerivativeProduct L a b) z :=
    (((L.analyticOnNhd_derivWeierstrassP z hZero).continuousAt.mul (hcont a haAux6)).mul
      (hcont b hb2)).mul (hcont (a + b) hAB.2)
  have hcz : halfPeriodDerivativeProduct L a b z = c :=
    tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) (hc' z)
  have hLimitEq2 : c = latticeDiscriminant2 L :=
    tendsto_nhds_unique (hc' 0) (tendsto_half_period_product hF hH hP hDataZ hA hB hAB)
  exact hcz.trans hLimitEq2

end ArithmeticResults
