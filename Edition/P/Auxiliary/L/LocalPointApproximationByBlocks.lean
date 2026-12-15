/- Reading edition
Constructs fixed local points at pairwise coprime squarefree moduli and combines distance
and Gram estimates to approximate a weighted sum over blocks.
-/

module

public import P.Auxiliary.M.ModulusGrowthAndBlockFixedPoints

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BlockLocalApproximation
variable {R : GrowthScale} {a b c : ℕ → ℕ}

noncomputable def logDeriv2 (W : HeightEstimateModel R a b c) (d : HeightEstimateModel.Datum3 R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.matrixBlock α = k} => d.Z α) fun p => top R.n 1 p.2

def intermediate_bounds_of_final_bound (d : HeightEstimateModel.Datum3 R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem exists_coprime_block_fixed_points (W : HeightEstimateModel R a b c) (d : HeightEstimateModel.Datum3 R) {N : ℕ →
    ℕ} (hN : R.ExpBounded (constantLift N))
    (hNPos7 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (Place2.fin (u β)).withinBounds R ∧ (Place2.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjectiveVarieties2, GrowthScale.DisjointCoordinateStabilizers H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • logDeriv2 W d (l β))) ≤ secondErrorBound R.n r * r * √W.toHeightModel.topGram := by
  obtain ⟨𝒢, hJoin, hMainBound, hGood⟩ := W.good (intermediate_bounds_of_final_bound d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, hBlockProp⟩ := R.exists_disjoint_prime_products 𝒢 hJoin hMainBound N hN hNPos7 m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hJoin i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hProductFamilyProp⟩ := exists_congruence_stabilizers d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hBlockProp hcop hr ht
  have point := fun β => (hH.exists_subgroup β).elim fun G hG => (exists_fixed_point_approx W.toHeightModel (𝔖 :=
      intermediate_bounds_of_final_bound d)
    (fun i => (hPs β i).trans (hJoin i)) (fun P hP => hGood P (hP.mono fun i hi => hPs β i hi))
    (fin_within_bounds_of_pos_log_limit hw (hBlockProp β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.lowerLt α⟩) (d.hCoordFamily (l β)) hr G
    fun g hg α => hProductFamilyProp β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix controlled_approx_of_same_point using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨fin_within_bounds_of_pos_log_limit hw (hBlockProp β),
      GrowthScale.ultralimit_eq_of_tendsto (hBlockProp β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, controlled_approx_of_same_point⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)

theorem local_pairing_lower_of_dist_le (W : HeightModel R) {𝔭 : Place2} (h : 𝔭.withinBounds R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (controlled_approx_of_same_point : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * pairing2 x ω - norm2 x * e ≤ W.busemannSlope 𝔭 x p := by
  have h₁ := W.gramLe 𝔭 x (r • ω) h
  have h₂ := W.pairing_sub_le_norm_mul_dist h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left controlled_approx_of_same_point (dist_nonneg : 0 ≤ norm2 x)
  rw [GramCone.gram_smul_right] at h₁
  rw [dist_comm] at h₂
  linarith

theorem dist_local_zero_le_of_dist_le (W : HeightModel R) {𝔭 : Place2} (h : 𝔭.withinBounds R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (controlled_approx_of_same_point : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * norm2 ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.busemann 𝔭 _ h, GramCone.normOf_smul] at h₁
  linarith

theorem weighted_gram_lower_of_coeff_error (W : HeightEstimateModel R a b c) (d : HeightEstimateModel.Datum3 R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.heightFunctional d x - v * (∑ k, norm2 (logDeriv2 W d k)) * norm2 x ≤ ∑ k, s k * pairing2 x (logDeriv2 W d k) := by
  rw [HeightEstimateModel.heightFunctional, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (GramCone.abs_inner_le_norm_mul_norm x (logDeriv2 W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold logDeriv2 at this ⊢
  linarith

theorem exists_local_data_approx_blocks (W : HeightEstimateModel R a b c) (d : HeightEstimateModel.Datum3 R) {N : ℕ →
    ℕ} (hN : R.ExpBounded (constantLift N))
    (hNPos7 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (hWitness : 0 < v) :
    ∃ τ : W.toHeightModel.LocalPointData, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, norm2 (logDeriv2 W d k) + secondErrorBound R.n r * √W.toHeightModel.topGram) ∧
      ∀ x, W.heightFunctional d x - (v * ∑ k, norm2 (logDeriv2 W d k) + (∑ k, d.t k) * (secondErrorBound R.n r *
          √W.toHeightModel.topGram)) * norm2 x ≤
        τ.auxiliary_structure_of_components x := by
  choose B hB hB' using fun k => exists_nat_mul_lt_le_add (d.t_pos k) hWitness
  obtain ⟨m, l, hl⟩ := exists_multiset_enumeration B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, hBlockAux, hBlockCoprime, off, fixed, controlled_approx_of_same_point⟩ :=
      exists_coprime_block_fixed_points W d hN hNPos7 l (div_pos hWitness hr') hr fibre
  set e := secondErrorBound R.n r * √W.toHeightModel.topGram with he
  have he0 : 0 ≤ e := by
    rw [he, secondErrorBound]
    positivity
  have hPointApprox : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • logDeriv2 W d (l β))) ≤ r * e := fun β =>
    (controlled_approx_of_same_point β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have hDepthMulDistBound : ∀ β, (Place2.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k,
      norm2 (logDeriv2 W d k) + e) := fun β => by
    have h₁ := dist_local_zero_le_of_dist_le W.toHeightModel (ok β).1 _ _ (hPointApprox β)
    have h₂ : norm2 (logDeriv2 W d (l β)) ≤ ∑ k, norm2 (logDeriv2 W d k) :=
      Finset.single_le_sum (f := fun k => norm2 (logDeriv2 W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) hWitness.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => hBlockAux i h, hBlockCoprime,
      fixed, _, hDepthMulDistBound⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * pairing2 x (logDeriv2 W d (l β)) - v * (e * norm2 x) ≤ (Place2.fin (u β)).depth R * W.busemannSlope _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (local_pairing_lower_of_dist_le W.toHeightModel (ok β).1 x _ _ (hPointApprox β))
            (div_pos hWitness hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * pairing2 x (logDeriv2 W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := weighted_gram_lower_of_coeff_error W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ norm2 x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BlockLocalApproximation
