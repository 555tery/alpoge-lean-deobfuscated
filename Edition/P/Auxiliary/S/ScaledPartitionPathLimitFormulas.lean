/- Reading edition
Derives one-column and two-column limits for scaled supported paths from matrix functional
identities and transfers the limits to the reflected valuation.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimits
public import P.Auxiliary.C.CompatibilityReflectionAndEquivalence

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionPathLevels

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {r : TaggedMatrixRank
    (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem scaled_path_zero (x : PartitionPath BinaryIndex) : shift3 x 0 = PartitionPath.topPath := ite_eq_left le_rfl

theorem path_norm_sq_eq_quantile_inner (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : quantileNorm I x ^ 2 =
    PartitionPath.quantileInner I x x :=
  Real.sq_sqrt (quantile_inner_self_nonneg I x)

theorem path_limits_of_one_and_two_formulas (h : IsLimitRelation F r) (hx : IsAdmissible I x)
    (one : ∀ y ≥ (0 : ℝ), r.one2 ⟨PartitionPath.topPath, 0⟩ ⟨shift3 x y, 0⟩ = Real.exp (y ^ 2 * quantileNorm I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.onesRank (fun _ : Unit => ⟨PartitionPath.topPath, 0⟩)
      (fun o : Bool => if o then ⟨shift3 x y, β⟩ else ⟨PartitionPath.topPath, 0⟩) = gaussianExpMax (y * quantileNorm I x) β 0) :
    GaussianMomentLimits F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨PartitionPath.topPath, 0⟩) (fun _ : Unit => ⟨shift3 x y, 0⟩) 1 (fun _ => adapted_chain_top_path I)
      fun _ => hx.shift3 y).congr fun j => ?_
    simp only [neg_zero, up_zero]
    rw [ex_unit_matrix_eq_pair]
    exact pair_ex_eq_of_eqv one_pos top_path_approximation_trivial (eqv_refl _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨PartitionPath.topPath, 0⟩) (fun o : Bool => if o then ⟨shift3 x y, β⟩ else ⟨PartitionPath.topPath, 0⟩)
      (fun _ _ => 1) (fun _ => adapted_chain_top_path I) fun o => ?_).congr fun j => matrix_ex_eq_of_eqv one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [adapted_chain_top_path I, hx.shift3 y]
    · rw [neg_zero, up_zero]
      exact top_path_approximation_trivial
    · cases o
      · change ((canonicalConfig I j PartitionPath.topPath).up 0).IsBasis2
        rw [up_zero]
        exact top_path_approximation_trivial
      · exact eqv_refl _

theorem scaled_path_pairing_laws (h0 : PartitionFiltrationModel r) (hx : IsAdmissible I x) :
    IsGaussianRealizable r (fun _ : Bool => shift3 x) (fun _ : Bool => shift3 x) fun _ _ => PartitionPath.quantileInner I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.comparable_self

theorem path_limits_of_matrix_laws (h : IsLimitRelation F r) (h0 : PartitionFiltrationModel r) (hx :
    IsAdmissible I x) : GaussianMomentLimits F I x := by
  have hf := scaled_path_pairing_laws h0 hx
  refine path_limits_of_one_and_two_formulas h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.one_eq_exp (fun _ => scaled_path_zero x) (fun _ => scaled_path_zero x) true hy, path_norm_sq_eq_quantile_inner,
      sub_zero, zero_add]
  · exact hf.pairEval_col (fun _ => scaled_path_zero x) (fun _ => scaled_path_zero x) true hy β 0

theorem mirror_path_limits (hm : IsVerticalReflection F F') (h : IsLimitRelation F r) (h0 : PartitionFiltrationModel r)
    (hx : IsAdmissible I x) : GaussianMomentLimits F' I x := by
  have hf := scaled_path_pairing_laws h0 hx
  refine path_limits_of_one_and_two_formulas (h.reflect2 hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [reflected_one_zero_tags, hf.eval_row_base (fun _ => scaled_path_zero x) (fun _ => scaled_path_zero x) true hy,
      path_norm_sq_eq_quantile_inner, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.pairEval_row (fun _ => scaled_path_zero x) (fun _ => scaled_path_zero x) true hy β 0)
    refine congrArg NNReal.toReal ((r.dual_rank_apply _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.neg2]

theorem tail_le_one_sub_tail_neg {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussianTail σ b ≤ 1 - gaussianTail σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : gaussianTail σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), gaussianTail]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc gaussianTail σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - gaussianTail σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, gaussianTail]

end AuxiliaryTheory.PlanarValuation.PartitionPathLevels
