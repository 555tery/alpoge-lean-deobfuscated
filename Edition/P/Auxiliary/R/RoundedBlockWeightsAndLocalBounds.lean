/- Reading edition
Rounds scaled block weights to positive integers, controls the resulting approximation
error, and constructs local point data giving a quantitative lower bound for Gram
pairings.
-/

module

public import P.Auxiliary.C.CoprimeBlockFixedPointConstruction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.CoprimeBlockApproximation
open BlockLocalApproximation
variable {R : GrowthScale} {σ : Type} [Fintype σ]

theorem exists_dist_bound_of_weight_diff_le_one (W : HeightModel R) {Z : σ → IntegerProcess} (h : HeightModel.StructuralData R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.dist_combination_sq_eq_sum h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.growth.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

omit [Fintype σ] in
theorem floor_block_weights_error_le_one (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(blockLevelWeights o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • blockLevelWeights o t) p| ≤ 1 := by
  simp only [blockLevelWeights, levelWeight, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

theorem exists_integer_block_weight_approximation (W : HeightModel R) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      BoundedTensorSublattice W Z z k (blockLevelWeights o fun α => k α) (e * r) ∧
      dist (W.K Z (blockLevelWeights o fun α => k α)) ((r : ℝ≥0) • W.K Z (blockLevelWeights o t)) ≤ e * r := by
  have weightedColumnBlocks := HeightModel.StructuralData.of_joint_box_law h
  obtain ⟨C, hC⟩ := exists_dist_bound_of_weight_diff_le_one W weightedColumnBlocks
  have hundred_le_lam : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∀ᶠ r : ℕ in atTop, c ≤ r * s := fun hs c =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop c
  obtain ⟨r, hr, one, eventually_low_gap_top, step⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun α =>
    hundred_le_lam (NNReal.coe_pos.2 (ht α)) 1).and ((hundred_le_lam he C).and (W.eventually_block_dist_le_epsilon_mul (σ := σ) (∑ α, t α) he)))).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr, fun α => ⟨Nat.floor_pos.2 (one α), hk α⟩,
    fun P Z₂ hP hg h₂ hc => step o _ (fun α => (hk α).trans ?_) hP hg (tower_constants_of_shift_range z) h h₂ hc, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun α => (t α : ℝ)) (fun α _ => (t α).coe_nonneg) (Finset.mem_univ α))
      r.cast_nonneg
  · rw [← W.combination_smul weightedColumnBlocks, mul_comm e]
    exact (hC _ _ (floor_block_weights_error_le_one o t r)).trans eventually_low_gap_top

theorem exists_local_data_approx_blocks {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.budget (z α)) {e v : ℝ} (he : 0 < e) (hWitness : 0 < v) :
    ∃ τ : W.toHeightModel.LocalPointData, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (norm2 (W.K Z (blockLevelWeights o t)) + 2 * e) ∧
      ∀ x, pairing2 x (W.K Z (blockLevelWeights o t)) - (v * norm2 (W.K Z (blockLevelWeights o t)) + 2 * e) * norm2 x ≤ τ.auxiliary_structure_of_components x := by
  set ω := W.K Z (blockLevelWeights o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := exists_integer_block_weight_approximation W.toHeightModel h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := exists_nat_mul_lt_le_add one_pos hWitness
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have secondaryExponentRate : ∀ α, m * (k α * (v / r)) < R.budget (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.budget (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, wittAdditionPullback, squarefree_cubic_curve_rhs, fixed, controlled_approx_of_same_point⟩ := exists_coprime_block_fixed_points W h st (fun α => (hk α).1) m (div_pos hWitness hr') secondaryExponentRate
  have hApproxBound2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (controlled_approx_of_same_point β) ((W.dist_le3 _ _ _ (ok β).1).trans close))
    linarith
  have hIdealAux : ∀ β, (Place2.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (norm2 ω + 2 * e) := fun β => by
    have h₁ := dist_local_zero_le_of_dist_le W.toHeightModel (ok β).1 _ _ (hApproxBound2 β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) hWitness.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => wittAdditionPullback i h, squarefree_cubic_curve_rhs, fixed, _, hIdealAux⟩,
    hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (pairing2 x ω - 2 * e * norm2 x) ≤ (Place2.fin (u β)).depth R * W.busemannSlope _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (local_pairing_lower_of_dist_le W.toHeightModel (ok β).1 x _ _ (hApproxBound2 β)) (div_pos hWitness hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * pairing2 x ω ≤ v * (norm2 x * norm2 ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (GramCone.abs_inner_le_norm_mul_norm x ω) (abs_nonneg _) hWitness.le
  have tail : m * v * (2 * e * norm2 x) ≤ 2 * e * norm2 x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith

theorem exists_pos_mul_and_rpow_le (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem rpow_three_quarters_mul_le {m v : ℝ} (hm : 0 ≤ m) (hWitness : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hWitness]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hWitness.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.CoprimeBlockApproximation
