/- Reading edition
Combines a block norm estimate with single-coordinate distance bounds to control the total
distance after successive replacements and establishes the required asymptotic error
estimate.
-/

module

public import P.Auxiliary.C.CompatibleLevelPointComparison

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.OffsetChoice
open GrowthScale HeightModel AuxiliarySummandComparison

variable {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ]

theorem norm_sq_block_weights_le {Z : σ → IntegerProcess} (h : StructuralData R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0} {b : ℝ}
    (ht : ∀ α, (t α : ℝ) ≤ b) : norm2 (W.K Z (blockLevelWeights o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.topGram) := by
  rw [GramCone.norm_sq_eq_weighted_step_sum, W.gram_combination_eq_sum h, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  have block : ∑ j : Fin R.n, ∑ j' : Fin R.n, (blockLevelWeights o t (α, j) : ℝ) * blockLevelWeights o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = t α ^ 2 * ((((o α : ℕ) + 1 : ℕ) : ℝ) * W.κ) := by
    simp [blockLevelWeights, levelWeight, apply_ite NNReal.toReal, sq]
  have hκ := W.growth.le
  have hb : 0 ≤ b := (t α).coe_nonneg.trans (ht α)
  rw [block, topGram]
  gcongr
  exacts [ht α, (o α).2]

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → IntegerProcess}

theorem sq_dist_block_update_le (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg : W.Good 𝔖 P) (hz : ∀ α, TowerConstants2 R 𝔖 (z α))
    (o : σ → Fin R.n) (k : σ → ℕ) (h : R.JointBoxLaw A z) {α : σ} {X : IntegerProcess} (h' : R.JointBoxLaw (Function.update A α X) z)
    (hc : R.CompatibleOrder (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (hDeltaNonneg : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.topGram ≤ δ ^ 2) (hN : norm2 (W.K A (blockLevelWeights o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (blockLevelWeights o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (blockLevelWeights o fun α => k α))) ^ 2 ≤ 8 * δ * N + 4 * δ ^ 2 := by
  have hX : R.BoxLaw X (z α) := by simpa only [Function.update_self] using h'.coordinate2 α
  have hAuxBound := (sq_dist_levelPoints_le_of_compatible W (o α) hP hg (hz α) (h.coordinate2 α) hX (k α) hc).trans hδ
  refine (W.dist_proj_update_sq_le (o := o α) (withinBounds_fin_of_eventually hP) hg.1 (fun β => mem_of_tower_constants (hz β)) α h h' _ (fun _ => rfl)
    (le_of_sq_le_sq hAuxBound hDeltaNonneg)).trans ?_
  gcongr

theorem dist_le_card_mul_step {𝔭 : Place2} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have chain : ∀ s : Finset σ, dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ, add_one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (step s α hα))
  simpa only [Finset.piecewise_univ, Finset.card_univ] using chain Finset.univ

theorem dist_block_le_card_mul_error (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg : W.Good 𝔖 P)
    (hz : ∀ α, TowerConstants2 R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : ∀ s : Finset σ, R.JointBoxLaw (s.piecewise C A) z)
    (hc : ∀ α, R.CompatibleOrder (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b) (hDeltaNonneg : 0 ≤ δ)
    (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.topGram ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.topGram)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (blockLevelWeights o fun α => k α))) (W.ν (.fin P) (W.K C (blockLevelWeights o fun α => k α))) ≤
      Fintype.card σ * e := by
  refine dist_le_card_mul_step W _ fun s α hα => le_of_sq_le_sq (le_trans ?_ he) he0
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  refine sq_dist_block_update_le W hP hg hz o k (h s) h' ?_ hDeltaNonneg (le_trans ?_ hδ)
    (Real.le_sqrt_of_sq_le (norm_sq_block_weights_le W (.of_joint_box_law (h s)) o hk))
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hα]
    exact hc α
  · have := scale_constant_nonneg W
    gcongr
    exact hk α

theorem eventually_exists_delta_sq_bounds (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧ 8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set θ := min 1 (η ^ 2 / (8 * M + 4)) with hθ
  have hPos14 : 0 < θ := by positivity
  have hThetaProp : θ ≤ 1 := min_le_left _ _
  have hEtaAux8 : θ * (8 * M + 4) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + |c'|) / θ ^ 2)] with r h1 hr
  rw [div_le_iff₀ (by positivity)] at hr
  refine ⟨θ * r, by positivity, ?_, ?_⟩
  · have hc' : c' ≤ |c'| * r := (le_abs_self c').trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    calc c * r + c' ≤ |c| * r + |c'| * r := add_le_add (by gcongr; exact le_abs_self c) hc'
      _ = (|c| + |c'|) * r := by ring
      _ ≤ r * θ ^ 2 * r := by gcongr
      _ = (θ * r) ^ 2 := by ring
  · calc 8 * (θ * r) * (M * r) + 4 * (θ * r) ^ 2 = θ * (8 * M + 4 * θ) * r ^ 2 := by ring
      _ ≤ θ * (8 * M + 4 * 1) * r ^ 2 := by gcongr
      _ ≤ η ^ 2 * r ^ 2 := by rw [mul_one]; gcongr
      _ = (η * r) ^ 2 := by ring

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.OffsetChoice
