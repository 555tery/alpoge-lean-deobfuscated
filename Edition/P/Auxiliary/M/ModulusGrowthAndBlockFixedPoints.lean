/- Reading edition
Uses normalized logarithmic growth and coprimality to construct disjoint coordinate
stabilizers preserving block congruences and obtains nearby fixed points for families of
size at most two.
-/

module

public import P.Auxiliary.C.CongruenceDistanceBoundsForSmallFamilies
public import P.Auxiliary.L.LinearCombinationScaleAndModuliBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BlockLocalApproximation
variable {R : GrowthScale}

theorem exists_multiset_enumeration {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp

theorem exists_nat_mul_lt_le_add {t v : ℝ} (ht : 0 < t) (hWitness : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht hWitness))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ hWitness] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ hWitness).1 h₁, by linarith⟩

theorem batched_rep_of_log_div_J_tendsto {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.ExpBounded (constantLift u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  rw [div_lt_iff₀ hIndexJ] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)

theorem eventually_two_le_of_pos_log_limit {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi

theorem fin_within_bounds_of_pos_log_limit {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (Place2.fin u).withinBounds R :=
  ⟨eventually_two_le_of_pos_log_limit hw h, batched_rep_of_log_div_J_tendsto h, fun _ e => nomatch e⟩

theorem tendsto_log_prod_pow_div_J {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem compatible_order_of_eventually_dvd {Q Q' : ℕ → ℕ} {Z Z' : IntegerProcess} (h : R.CompatibleOrder Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.CompatibleOrder Q' Z Z' :=
  GrowthScale.IsInverseScaleError.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))

theorem exists_congruence_stabilizers (d : HeightEstimateModel.Datum3 R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m →
    ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjectiveVarieties2, GrowthScale.DisjointCoordinateStabilizers H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.matrixBlock α = c b → R.CompatibleOrder (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine GrowthScale.exists_coprime_block_actions (fun α => (d.hCoordFamily (d.matrixBlock α)).1 ⟨α,
      rfl⟩) d.matrixBlock c (fun b i => u b i ^ r) ?_
    (d.exists_uniform_multiplier_of_lifts (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => eventually_two_le_of_pos_log_limit hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have hFiberBound := tendsto_log_prod_pow_div_J (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨batched_rep_of_log_div_J_tendsto hFiberBound, (GrowthScale.ultralimit_eq_of_tendsto hFiberBound).trans_lt (ht k)⟩

theorem exists_fixed_point_approx (W : HeightModel R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (hJoinShiftedUnit : ∀ i,
    Ps i ⊆ R.joinShiftedUnit i)
    (hGrowth18 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.Good 𝔖 P)
    (ok : (Place2.fin fun i => ∏ P ∈ Ps i, P).withinBounds R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, HeightModel.TowerConstants2 R 𝔖 (z α) ∧ 0 < R.budget (z α)) {Z : σ →
        IntegerProcess} (h : R.JointBoxLaw Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjectiveVarieties2)
    (hG : ∀ g ∈ G, ∀ α, R.CompatibleOrder (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ secondErrorBound R.n r * r * √W.topGram := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjectiveVarieties2)⟩
  obtain ⟨p, fix, hpBound⟩ := CompleteCATZeroSpace.exists_fixedPoint_of_bounded_orbit (G := G)
    (W.ν (.fin fun i => ∏ P ∈ Ps i, P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) (secondErrorBound R.n r * r * √W.topGram)
    fun g => by
      rw [Subgroup.smul_def, ← W.actOn _ _ _ ok, W.smul_comm2, W.smul_combination _ _ _ fun α => ⟨_, h.coordinate2 α⟩, dist_comm]
      refine W.dist_prod_place_map_le Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hJoinShiftedUnit i hP)).2) ok fun P hP => ?_
      refine W.scaled_K_dist_le_of_card_le_two (hP.mono fun i hi => hJoinShiftedUnit i hi) (hGrowth18 P hP) hσ hz h
          (h.smul g) hr fun α => ?_
      exact compatible_order_of_eventually_dvd (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, hpBound⟩

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BlockLocalApproximation
