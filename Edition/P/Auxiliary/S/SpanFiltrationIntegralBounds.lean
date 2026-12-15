/- Reading edition
Studies span filtrations from shifted lattice steps, proving membership, scaling and
monotonicity, and sandwiches a functional between integrals of shift overlap and growth
rate of their saturations.
-/

module

public import P.Auxiliary.U.UpperRayLimitsAndReconstruction
import P.Auxiliary.G.GaussianHingeAndTailIntegrals
import P.Auxiliary.I.IntegratedOverlapVolumeBound
import P.Auxiliary.S.SaturationAndGrowthBounds
import P.Auxiliary.M.MeasuredLatticeMonotoneLimits
import P.Auxiliary.S.SaturatedColumnSpanGrowthBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
open GrowthRateBounds Closed2

theorem GrowthRateBounds.integrable_shifted_step_sub (d β : ℝ) :
    Integrable fun b => scaledGaussianTail d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => antitone_neg_indicator zero_le_one (sub_le_sub_right h β))
      (antitone_neg_indicator zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((integrable_centered_gaussianTail d).comp_sub_right β).add steps

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : Functional N}

namespace Realization
variable (R : Realization Q f) (hQ : ChainClosure Q) (hf : BoxEstimates Q f) (hp : SatisfiesHingeLaw Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Scheme2 N ρ κ} (hs : s.IsStandard Q)
include hQ hf hp hs

theorem spanStep_mem (b : ℝ) : R.towerSpan s b ∈ R.T.C ρ := matrixSpan_mem_closed _ fun i =>
    (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) _).1.1

theorem spanStep_le_pow (b : ℝ) : R.towerSpan s b ≤ R.T.o.pow ρ := span_le_origin_pow fun i =>
    (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) _).1

theorem antitone_shifted_span : Antitone (R.towerSpan s) := fun _ _ h =>
  SchemeComparison.shift_span_mono _ fun i => R.antitone_upper_ray hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem spanStep_scale {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.towerSpan (s.scale_transfer_props ξ) b = R.towerSpan s (b / ξ) := by
  refine congrArg (SubmoduleModel.Sub.span_bounded_elements_eq_top s.v) (funext fun i => ?_)
  rw [← R.upper_ray_scale hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem integrable_of_sandwich {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.shiftOverlap (R.towerSpan s b) φ / φ ≤ g b) (high : ∀ b,
        g b ≤ R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (antitone_neg_indicator (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => integrable_shifted_step_sub (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (integrable_shifted_step_sub (s.x i).norm (s.β i)).abs)
  · have h := (sum_growthRate_le_shiftOverlap (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (growthRate_le_card (saturation_and_growth_limit (R.spanStep_mem hQ hf hp hs b)
        (R.spanStep_le_pow hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((growthRate_saturate_span_le_sum fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem antitone_saturation_spanStep : Antitone fun b => R.T.hom_isSaturated (R.towerSpan s b) := fun x y h =>
  saturate_mono (R.spanStep_mem hQ hf hp hs y) (R.spanStep_mem hQ hf hp hs x) (R.spanStep_le_pow hQ hf hp hs x)
    (R.antitone_shifted_span hQ hf hp hs h)

theorem integrable_growthRate_sub :
    Integrable fun b => R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_of_sandwich hQ hf hp hs
    (fun x _ h => LatticeGrowth.shiftOverlap_mono (saturation_and_growth_limit (R.spanStep_mem hQ hf hp hs x)
        (R.spanStep_le_pow hQ hf hp hs x)).1.2.1
      (R.antitone_saturation_spanStep hQ hf hp hs h) zero_le_one) one_pos
    (fun b => shiftOverlap_div_le_growthRate (R.spanStep_mem hQ hf hp hs b) (R.spanStep_le_pow hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_shiftOverlap_sub {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.shiftOverlap (R.towerSpan s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_of_sandwich hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (LatticeGrowth.shiftOverlap_mono (R.spanStep_le_pow hQ hf hp hs x) (R.antitone_shifted_span hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => shiftOverlap_div_le_growthRate (R.spanStep_mem hQ hf hp hs b) (R.spanStep_le_pow hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem span_tensorPow_mem : SubmoduleModel.Sub.span_bounded_elements_eq_top s.v (fun i =>
    R.T.scale2 (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.toMeasuredLattice.combine_mem (rightInvertible_of_basis_columns hs.2) fun i => shift_mem_lattice _ (R.U_mem_lattice (hs.1 i))

theorem integral_shiftOverlap_sub_le {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.shiftOverlap (R.towerSpan s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine integral_shiftOverlap_le_volume (R.span_tensorPow_mem hs) (R.spanStep_mem hQ hf hp hs) (R.spanStep_le_pow hQ hf hp hs)
    (R.antitone_shifted_span hQ hf hp hs) (fun b => ?_) hφ (R.integrable_shiftOverlap_sub hQ hf hp hs hφ)
  have mem := fun i b => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) b).1.1
  rw [towerSpan, shift_matrixSpan _ _ fun i => mem i _]
  refine SchemeComparison.shift_span_mono _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, shift_add5 _ _ (mem i _)]
  exact (shift_le_shift_iff _ (R.T.tensorPow_mem _ _ (mem i _)) (R.mem _ (hs.1 i))).2
      ((R.isClosedLUB_shifted_upper_rays hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem le_integral_growthRate :
    f s ≤ ∫ b, (R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => saturation_and_growth_limit (R.spanStep_mem hQ hf hp hs b) (R.spanStep_le_pow hQ hf hp hs b)
  have mem := fun i b => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, hSupWitness⟩ := exists_lub_volume_eq_integral (fun b => (sat b).1) (R.antitone_saturation_spanStep hQ hf hp hs)
    (R.integrable_growthRate_sub hQ hf hp hs)
  rw [← R.value s hs, ← hSupWitness]
  refine LatticeGrowth.volume_mono hn (R.span_tensorPow_mem hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.tensorPow_mem (s.β i) n sup.1
  have le : (R.U (s.x i)).mapVector (fun j => s.v j i) ≤ R.T.scale2 (s.β i) n := by
    refine mapVector_le_of_closedLUB (mem i) (R.isClosedLUB_shifted_upper_rays hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.upperRay (s.x i) b).mapVector (fun j => s.v j i) ≤ R.T.hom_isSaturated (R.towerSpan s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, towerSpan] using
        SchemeComparison.mapVector_le_columnSpan s.v (fun i' => R.upperRay (s.x i') (b + s.β i - s.β i')) i
    refine ((shift_le_shift_iff _ (R.T.mapMem _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, shift_add5 _ _ (sat _).1.1]
    exact (shift_le_shift_iff _ (R.T.tensorPow_mem _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have hNegBetaBound := (shift_le_shift_iff (-s.β i) (R.T.mapMem _ _ hU) hn').2 le
  rw [← shift_add5 _ _ sup.1, neg_add_cancel, shift_zero sup.1] at hNegBetaBound
  exact (tensorPow_mapVector _ _ hU).ge.trans hNegBetaBound
end Realization

end AuxiliaryTheory
