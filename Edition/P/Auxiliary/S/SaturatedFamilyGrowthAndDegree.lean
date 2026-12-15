/- Reading edition
Identifies growth rate with evaluation dimension at nonzero points, proves modularity of
growth for finite-degree families, and bounds degree under dimension-preserving
pushforward over infinite fields.
-/

module

public import P.Auxiliary.S.SaturatedFamilyOperations
import P.Auxiliary.E.EvaluationBoundsForGradedFamilies

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace SaturatedFamily
variable (𝔟 otherFamily2 : SaturatedFamily M)
theorem dim_eval_image_succ_eq_sub {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteRankModel.size2 (M := M) ((𝔟.b (e + 1)).map (evalRow p (e + 1))) = FiniteRankModel.size2 (𝔟.b (e +
        1)) - FiniteRankModel.size2 (𝔟.b e) := by
  rw [GradedSaturation.dim_eq_eval_add_comap_shift hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (GradedSaturation.perp_pair_ne_zero hp),
      add_sub_cancel_right]

theorem monotone_eval_image {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (evalRow p e) :=
    GradedSaturation.monotone_eval_image 𝔟.sat.mul hp

private theorem eval_image_le_eval (p : K × K) (e : ℕ) : (𝔟.b e).map (evalRow p e) ≤ 𝔟.eval2 p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (evalRow p e)) e

private theorem tendsto_dim_diff_dim_eval {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2 (𝔟.b e)) atTop (𝓝
        (FiniteRankModel.size2 (𝔟.eval2 p))) := by
  simp only [← 𝔟.dim_eval_image_succ_eq_sub hp]
  exact (CompleteValuedLattice.tendsto_val_iSup (L := M.Sub Unit) (𝔟.monotone_eval_image hp)).comp (tendsto_add_atTop_nat 1)

private theorem monotone_dim_diff : Monotone fun e => FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2
    (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.dim_eval_image_succ_eq_sub (pointToModel_ne_zero OnePoint.infty)]
  exact FiniteRankModel.dim_mono (𝔟.monotone_eval_image (pointToModel_ne_zero _) (Nat.succ_le_succ h))

theorem tendsto_dim_diff_growthRate : Tendsto (fun e => FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2
    (𝔟.b e)) atTop (𝓝 𝔟.growthRate) :=
  tendsto_atTop_ciSup 𝔟.monotone_dim_diff
    ⟨_, Set.forall_mem_range.2 (𝔟.monotone_dim_diff.ge_of_tendsto (𝔟.tendsto_dim_diff_dim_eval (pointToModel_ne_zero OnePoint.infty)))⟩

theorem dim_eval_eq_growthRate {p : K × K} (hp : p ≠ 0) : FiniteRankModel.size2 (𝔟.eval2 p) = 𝔟.growthRate :=
  tendsto_nhds_unique (𝔟.tendsto_dim_diff_dim_eval hp) 𝔟.tendsto_dim_diff_growthRate

theorem eval_smul_of_ne_zero (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.eval2 (c • p) = 𝔟.eval2 p :=
  iSup_congr fun e => by rw [GradedSaturation.evalRow_smul, SubmoduleModel.Sub.map_smul_of_isUnit (pow_ne_zero _ hc).isUnit]

theorem eval_mono {𝔟 otherFamily2 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily2) (p : K × K) : 𝔟.eval2 p ≤ otherFamily2.eval2 p :=
  iSup_mono fun e => SubmoduleModel.Sub.map_mono2 _ (le_iff_pointwise.1 h e)

theorem monotone_growth_deficit : Monotone fun e : ℕ => e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.monotone_dim_diff.ge_of_tendsto 𝔟.tendsto_dim_diff_growthRate e
    push_cast
    linarith

private theorem dim_le_mul_growthRate (e : ℕ) : FiniteRankModel.size2 (𝔟.b e) ≤ e * 𝔟.growthRate := by
  simpa [GradedSaturation.dim_fin_zero] using 𝔟.monotone_growth_deficit e.zero_le

theorem degree_nonneg : 0 ≤ 𝔟.degree4 := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.dim_le_mul_growthRate e)

theorem HasFiniteDegree.tendsto_pairing {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    Tendsto (fun e : ℕ => e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e)) atTop (𝓝 𝔟.degree4) :=
        tendsto_atTop_ciSup 𝔟.monotone_growth_deficit h

private theorem HasFiniteDegree.growth_deficit_le_degree {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (e :
    ℕ) : e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e) ≤ 𝔟.degree4 := le_ciSup h e

private theorem finiteDegree_and_le_of_deficit_le {𝔟 : SaturatedFamily M} {C : ℝ} (h : ∀ e : ℕ,
    e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e) ≤ C) :
    𝔟.HasFiniteDegree ∧ 𝔟.degree4 ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem growthRate_eq_of_linear_bounds {𝔟 : SaturatedFamily M} {ρ C : ℝ} (low : ∀ e : ℕ,
    e * ρ - C ≤ FiniteRankModel.size2 (𝔟.b e))
    (high : ∀ e : ℕ, FiniteRankModel.size2 (𝔟.b e) ≤ e * ρ) : 𝔟.growthRate = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * FiniteRankModel.size2 (𝔟.b e)) atTop (𝓝 𝔟.growthRate) := by
    simpa only [Finset.sum_range_sub fun e => FiniteRankModel.size2 (𝔟.b e), GradedSaturation.dim_fin_zero,
        sub_zero] using 𝔟.tendsto_dim_diff_growthRate.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have hePos : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ hePos, mul_sub, mul_inv_cancel_left₀ hePos.ne']
    exact low e
  · exact (inv_mul_le_iff₀ hePos).2 (high e)

theorem eval_const2 (S : M.Sub Unit) (p : K × K) : (const S).eval2 p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => GradedSaturation.productSub_const S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).eval_image_le_eval p 1).trans_eq' ?_)
  · rw [hb]
    exact (SubmoduleModel.Sub.map_pow_le _ S).trans_eq (SubmoduleModel.Sub.pow_unit S)
  · rw [hb, SubmoduleModel.Sub.map_pow2 (s := Matrix.of fun _ _ => 1), SubmoduleModel.Sub.pow_unit]
    ext
    simp [Matrix.mul_apply, evalRow]

theorem growthRate_const (S : M.Sub Unit) : (const S).growthRate = FiniteRankModel.size2 S := by
  rw [← (const S).dim_eval_eq_growthRate (pointToModel_ne_zero OnePoint.infty), eval_const2]

theorem const_finiteDegree_and_degree_zero (S : M.Sub Unit) : (const S).HasFiniteDegree ∧ (const S).degree4 = 0 := by
  have h := finiteDegree_and_le_of_deficit_le (𝔟 := const S) (C := 0) fun e => by
    rw [growthRate_const, show (const S).b e = productSub fun _ => S from rfl, rank_sigmaTensor]
    simp
  exact ⟨h.1, h.2.antisymm (degree_nonneg _)⟩

theorem const_top_apply (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := sigmaTensor_top
theorem const_bot_apply (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := sigmaTensor_bot

section
variable [Infinite K] {𝔟 otherFamily2}
set_option linter.unusedSectionVars false
omit [Infinite K] in
private theorem dim_sup_eq_add_sub_dim_inf (𝔟 otherFamily2 : SaturatedFamily M) (e : ℕ) : FiniteRankModel.size2 (M :=
    M) (𝔟.b e ⊔ otherFamily2.b e) =
    FiniteRankModel.size2 (𝔟.b e) + FiniteRankModel.size2 (otherFamily2.b e) - FiniteRankModel.size2 ((𝔟.inf2 otherFamily2).b e) :=
  eq_sub_of_add_eq (FiniteRankModel.dim_sup_add_dim_inf _ _)

omit [Infinite K] in
private theorem dim_eval_sup_le_sub_dim_inter (𝔟 otherFamily2 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteRankModel.size2 (M := M) ((𝔟.b e ⊔ otherFamily2.b e).map (evalRow p e)) ≤ 𝔟.growthRate +
        otherFamily2.growthRate - FiniteRankModel.size2 (M := M) (𝔟.eval2 p ⊓ otherFamily2.eval2 p) := by
  rw [← 𝔟.dim_eval_eq_growthRate hp, ← otherFamily2.dim_eval_eq_growthRate hp, ← FiniteRankModel.dim_sup_add_dim_inf,
      add_sub_cancel_right, SubmoduleModel.Sub.map_sup2]
  exact FiniteRankModel.dim_mono (sup_le_sup (𝔟.eval_image_le_eval p e) (otherFamily2.eval_image_le_eval p e))

theorem scaled_inter_rank_le_val_inf (𝔟 otherFamily2 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.inf2 otherFamily2).growthRate ≤ FiniteRankModel.size2 (M := M) (𝔟.eval2 p ⊓ otherFamily2.eval2 p) := by
  rw [← dim_eval_eq_growthRate _ hp]
  exact FiniteRankModel.dim_mono (le_inf (eval_mono (le_iff_pointwise.2 fun _ =>
      inf_le_left) p) (eval_mono (le_iff_pointwise.2 fun _ => inf_le_right) p))

private theorem dim_eval_sup_le_sub_growthRate_inf (𝔟 otherFamily2 : SaturatedFamily M) (s : OnePoint K) (e : ℕ) :
    FiniteRankModel.size2 (M := M) ((𝔟.b e ⊔ otherFamily2.b e).map (evalRow (point2 s) e)) ≤ 𝔟.growthRate +
        otherFamily2.growthRate - (𝔟.inf2 otherFamily2).growthRate :=
  (dim_eval_sup_le_sub_dim_inter 𝔟 otherFamily2 (pointToModel_ne_zero s) e).trans (sub_le_sub_left
      (scaled_inter_rank_le_val_inf 𝔟 otherFamily2 (pointToModel_ne_zero s)) _)

theorem HasFiniteDegree.inf2 (h : 𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) : (𝔟.inf2 otherFamily2).HasFiniteDegree :=
  (finiteDegree_and_le_of_deficit_le (C := 𝔟.degree4 + otherFamily2.degree4) fun e => by
    have := GradedSaturation.dim_le_of_eventually_eval_le (.of_forall fun s => dim_eval_sup_le_sub_growthRate_inf 𝔟 otherFamily2 s e)
    rw [dim_sup_eq_add_sub_dim_inf] at this
    linarith [h.growth_deficit_le_degree e, h'.growth_deficit_le_degree e]).1

theorem gen_finiteDegree_of_linear_bounds {a : StructuralData M} (h : a.IsShiftStable) (ρ C : ℝ) (homogeneousEvaluation :
    ∀ s e, FiniteRankModel.size2 (M := M) ((a e).map (evalRow (point2 s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ FiniteRankModel.size2 (a e)) :
    (gen a h).HasFiniteDegree ∧ (gen a h).growthRate = ρ ∧ (gen a h).degree4 ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => FiniteRankModel.size2 (M := M) (⨆ e, (a e).map (evalRow (point2 s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ FiniteRankModel.size2 ((gen a h).b e) := fun e =>
      (hlg e).trans (FiniteRankModel.dim_mono (GradedSaturation.le_saturation a e))
  have hrk : (gen a h).growthRate = ρ := growthRate_eq_of_linear_bounds low (GradedSaturation.dim_saturation_le_mul
      h homogeneousEvaluation)
  have third_joint_of_generation_and_bounds := finiteDegree_and_le_of_deficit_le (𝔟 := gen a h) (C :=
      C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨third_joint_of_generation_and_bounds.1, hrk, third_joint_of_generation_and_bounds.2,
      GradedSaturation.le_saturation a, GradedSaturation.tendsto_dim_genericFiber_of_growth h homogeneousEvaluation hlg⟩

private theorem join_finiteDegree_and_growthRate (h : 𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) :
    (𝔟.join2 otherFamily2).HasFiniteDegree ∧ (𝔟.join2 otherFamily2).growthRate = 𝔟.growthRate + otherFamily2.growthRate -
        (𝔟.inf2 otherFamily2).growthRate :=
  (gen_finiteDegree_of_linear_bounds (𝔟.sat.mul.sup2 otherFamily2.sat.mul) _ (𝔟.degree4 + otherFamily2.degree4)
      (dim_eval_sup_le_sub_growthRate_inf 𝔟 otherFamily2) fun e => by
    rw [dim_sup_eq_add_sub_dim_inf]
    linarith [h.growth_deficit_le_degree e, h'.growth_deficit_le_degree e,
        (𝔟.inf2 otherFamily2).dim_le_mul_growthRate e]).imp_right And.left

theorem HasFiniteDegree.join2 (h : 𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) :
    (𝔟.join2 otherFamily2).HasFiniteDegree := (join_finiteDegree_and_growthRate h h').1
theorem growthRate_join_add_inf (h : 𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) :
    (𝔟.join2 otherFamily2).growthRate + (𝔟.inf2 otherFamily2).growthRate = 𝔟.growthRate + otherFamily2.growthRate :=
  eq_sub_iff_add_eq.1 (join_finiteDegree_and_growthRate h h').2
theorem le_join_left2 : 𝔟 ≤ 𝔟.join2 otherFamily2 :=
  le_iff_pointwise.2 fun e => le_sup_left.trans (GradedSaturation.le_saturation (fun e => 𝔟.b e ⊔ otherFamily2.b e) e)
theorem le_join_right : otherFamily2 ≤ 𝔟.join2 otherFamily2 :=
  le_iff_pointwise.2 fun e => le_sup_right.trans (GradedSaturation.le_saturation (fun e => 𝔟.b e ⊔ otherFamily2.b e) e)

theorem drop (h : 𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) (T : Finset (OnePoint K)) :
    (𝔟.join2 otherFamily2).degree4 + (𝔟.inf2 otherFamily2).degree4 + ∑ s ∈ T, (FiniteRankModel.size2 (M :=
        M) (𝔟.eval2 (point2 s) ⊓ otherFamily2.eval2 (point2 s)) - (𝔟.inf2 otherFamily2).growthRate)
      ≤ 𝔟.degree4 + otherFamily2.degree4 := by
  obtain ⟨q, hq, lagrangeBasis⟩ := GradedSaturation.exists_poly_dim_le_sum_eval_add (M := M) T
  refine le_of_tendsto' (((h.join2 h').tendsto_pairing.add
    ((h.inf2 h').tendsto_pairing.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := lagrangeBasis e _ rfl (𝔟.b (e + T.card) ⊔ otherFamily2.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => dim_eval_sup_le_sub_dim_inter 𝔟 otherFamily2 (pointToModel_ne_zero s) (e + T.card)
  have h₃ : FiniteRankModel.size2 (M := M) ((𝔟.b (e + T.card) ⊔ otherFamily2.b (e + T.card)).comap2 (multMatrix q e (e + T.card))) ≤
      FiniteRankModel.size2 ((𝔟.join2 otherFamily2).b e) :=
          FiniteRankModel.dim_mono (GradedSaturation.comap_linear_product_le_saturation (a := fun e =>
          𝔟.b e ⊔ otherFamily2.b e) hq rfl)
  have h₄ := h.growth_deficit_le_degree (e + T.card)
  have h₅ := h'.growth_deficit_le_degree (e + T.card)
  rw [dim_sup_eq_add_sub_dim_inf] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (join_finiteDegree_and_growthRate h h').2,
    Nat.cast_add] at *
  linarith

theorem tendsto_val_inf_apply (h : 𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) :
    Tendsto (fun s : OnePoint K => FiniteRankModel.size2 (M := M) (𝔟.eval2 (point2 s) ⊓ otherFamily2.eval2
        (point2 s))) cofinite (𝓝 (𝔟.inf2 otherFamily2).growthRate) := by
  have := GradedSaturation.tendsto_zero_of_finset_sum_le (c := 𝔟.degree4 + otherFamily2.degree4) (fun s =>
      sub_nonneg.2 (scaled_inter_rank_le_val_inf 𝔟 otherFamily2 (pointToModel_ne_zero s)))
    fun T => by linarith [drop h h' T, (𝔟.join2 otherFamily2).degree_nonneg, (𝔟.inf2 otherFamily2).degree_nonneg]
  simpa using this.add_const (𝔟.inf2 otherFamily2).growthRate
end

theorem pushforward_degree_and_eval_limit [Infinite K] {N : FiniteRankModel.{0} K} (d :
    FiniteRankModel.DimensionPreservingMap M N) (h : 𝔟.HasFiniteDegree) :
    (𝔟.pushforward2 d).HasFiniteDegree ∧ (𝔟.pushforward2 d).growthRate = 𝔟.growthRate ∧ (𝔟.pushforward2 d).degree4 ≤ 𝔟.degree4 ∧
      Tendsto (fun s => ValuedLattice.dist2 ((𝔟.pushforward2 d).eval2 (point2 s)) (d.inducedMap Unit (𝔟.eval2
          (point2 s)))) cofinite (𝓝 0) := by
  have homogeneousEvaluation : ∀ s e, (d.inducedMap (Fin e) (𝔟.b e)).map (evalRow (point2 s) e) ≤
      d.inducedMap Unit (𝔟.eval2 (point2 s)) := fun s e =>
    (d.map_le _ _).trans ((d.inducedMap Unit).monotone (𝔟.eval_image_le_eval _ e))
  have hgr : ∀ s, FiniteRankModel.size2 (d.inducedMap Unit (𝔟.eval2 (point2 s))) = 𝔟.growthRate :=
      fun s => by rw [d.rank_split_eq, 𝔟.dim_eval_eq_growthRate (pointToModel_ne_zero s)]
  obtain ⟨fin, hrk, third_joint_of_generation_and_bounds, le, lim⟩ := gen_finiteDegree_of_linear_bounds
      (𝔟.sat.mul.pushforward2 d) 𝔟.growthRate 𝔟.degree4
    (fun s e => (FiniteRankModel.dim_mono (homogeneousEvaluation s e)).trans_eq
        (hgr s)) fun e => by rw [d.rank_split_eq]; linarith [h.growth_deficit_le_degree e]
  refine ⟨fin, hrk, third_joint_of_generation_and_bounds, squeeze_zero (fun s => ValuedLattice.valDist_nonneg _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.growthRate).const_mul 2)⟩
  have h₁ := FiniteRankModel.dim_sup_add_dim_inf ((𝔟.pushforward2 d).eval2 (point2 s)) (d.inducedMap Unit (𝔟.eval2 (point2 s)))
  have h₂ : FiniteRankModel.size2 (M := N) (⨆ e, (d.inducedMap (Fin e) (𝔟.b e)).map (evalRow (point2 s) e)) ≤
      FiniteRankModel.size2 (M := N) ((𝔟.pushforward2 d).eval2 (point2 s) ⊓ d.inducedMap Unit (𝔟.eval2 (point2 s))) :=
    FiniteRankModel.dim_mono (le_inf (iSup_mono fun e => SubmoduleModel.Sub.map_mono2 _ (le e)) (iSup_le (homogeneousEvaluation s)))
  rw [hgr, dim_eval_eq_growthRate _ (pointToModel_ne_zero s), show (𝔟.pushforward2 d).growthRate = 𝔟.growthRate from hrk] at h₁
  simp only [ValuedLattice.dist2, FiniteRankModel.val_eq_dim]
  linarith
end SaturatedFamily
end LocalModels
end AuxiliaryTheory
