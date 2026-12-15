/- Reading edition
Combines integral bounds for scaled schemes with saturation and upper ray filtration
properties to construct rational dimension models for partition paths under the stated
model assumptions.
-/

module

public import P.Auxiliary.U.UpperRayLimitsAndReconstruction
import P.Auxiliary.S.SpanFiltrationIntegralBounds
import P.Auxiliary.S.SaturationAndGrowthBounds
import P.Auxiliary.G.GaussianTailsAndIntegralComparison
import P.Auxiliary.M.MeasureTailsAndLatticeSplittings

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}

namespace Realization
variable (R : Realization Q f)
variable (hQ : ChainClosure Q) (hf : BoxEstimates Q f) (hp : SatisfiesHingeLaw Q f) {x : PartitionPath N}
include hQ hf hp
theorem integrable_and_bounds_scaled_scheme {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s :
    Scheme2 N ρ κ) (hs : s.IsStandard Q) :
    Integrable (fun b => R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.shiftOverlap (R.towerSpan s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.shiftOverlap (R.towerSpan s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.scale_transfer_props ξ) ∧
      f (s.scale_transfer_props ξ) ≤ ξ * ∫ b, (R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b <
          0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrable_growthRate_sub hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.integrable_shiftOverlap_sub hQ hf hp hs hφ, ?_⟩⟩
  have hs' : (s.scale_transfer_props ξ).IsStandard Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale : ∀ g : R.T.Sub ρ → ℝ,
      ∫ b, (g (R.towerSpan (s.scale_transfer_props ξ) b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
        ξ * ∫ b, (g (R.towerSpan s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.towerSpan s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ξ
    simpa only [R.spanStep_scale hQ hf hp hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.shiftOverlap S φ / φ) ▸ R.integral_shiftOverlap_sub_le hQ hf hp hs' hφ,
    rescale (fun S => R.T.growthRate (R.T.hom_isSaturated S)) ▸ R.le_integral_growthRate hQ hf hp hs'⟩
end Realization

namespace Realization
variable (R : Realization Q J) (hQ : ChainClosure Q) (h : importedIsModel Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : Scheme2 N ρ κ} {x : PartitionPath N}
include hQ h

private theorem scheme_span_isIntegralSaturated (hs : s.IsStandard Q) (b : ℝ) : R.T.isIntegralSaturated (R.towerSpan s b) := by
  have ho := R.spanStep_le_pow hQ h.additionLawsExistIff h.pair hs b
  refine (Closed2.saturated_iff_growth_eq_mul (R.spanStep_mem hQ h.additionLawsExistIff h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [Closed2.shiftOverlap, Closed2.shift_zero Closed2.base_pow_mem_closed, R.T.rel_eq_zero_of_le ho, ENNReal.toReal_zero, zero_mul]
  have e := R.ray_span_shift_overlap_scale hQ h.additionLawsExistIff h.pair (fun p : {x // Q x} => p.1) (fun p =>
      p.1.scale_transfer_props c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, PartitionPath.scale_zero2 hc⟩ c hc
    (fun v a ξ β hξ hBeta => by
      rw [← h.scale ⟨v, fun i => (a i).1.scale_transfer_props (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), hBeta⟩]
      simp only [Scheme2.scale_transfer_props, PartitionPath.scale_scale, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b - s.β i) zero_le_one
  simp only [R.upper_ray_scale hQ h.additionLawsExistIff h.pair (hs.1 _) hc, mul_one] at e
  exact e

private theorem scheme_value_eq_integral_growthRate (hs : s.IsStandard Q) :
    J s = ∫ b, (R.T.growthRate (R.towerSpan s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hPairAtOne := fun ξ hξ => ((R.integrable_and_bounds_scaled_scheme hQ h.additionLawsExistIff h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [GrowthRateBounds.saturate_eq_self (R.scheme_span_isIntegralSaturated hQ h hs _), div_one] at hPairAtOne
  refine le_antisymm ?_ (SchemeComparison.le_of_mul_sub_const_le_mul fun ξ hξ => (hPairAtOne ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (hPairAtOne 1 one_pos).2

variable (r : R.T.Reduction2 ℚ)

private theorem isFiltration_upperRay_image (hx : Q x) : IsFiltration (L := r.M.Sub Unit) fun b => r.ρ (R.upperRay x b) := by
  have hMeasurableNormMul : Measurable fun z : ℝ => x.norm * z := by fun_prop
  refine MeasureFiltrations.isFiltration_of_measure_tail (fun _ _ le =>
      r.ρ.mono (R.antitone_upper_ray hQ h.additionLawsExistIff h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) hMeasurableNormMul.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.upper_ray_saturated_and_growth hQ h.additionLawsExistIff h.pair hx b
    rw [FiniteRankModel.val_eq_dim, r.dim_reduction _ pure.1 pure.2.1, rk, map_measureReal_apply hMeasurableNormMul measurableSet_Ici]
    rfl
  · rw [FiniteRankModel.lattice_unitDim_eq, r.mass, map_measureReal_apply hMeasurableNormMul .univ, Set.preimage_univ, probReal_univ]

end Realization

theorem Realization.exists_measurable_rep (R : Realization Q J) (hQ : ChainClosure Q) (h : importedIsModel Q J Δ) :
    ∃ (M : FiniteRankModel.{0} ℚ) (F : PartitionPath N → M.F), DegreeCompatible Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.nonempty_rational_reduction (R.is_trivial_scaling hQ h)
  let F : PartitionPath N → r.M.F := fun x => if hx : Q x then Filtration2.of_dist_le2 _ (R.isFiltration_upperRay_image hQ h r hx) else 0
  have step : ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.upperRay x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, Filtration2.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.upper_ray_top_path hQ h.additionLawsExistIff h.pair, Filtration2.zero_step]
    split_ifs
    · rw [← SubmoduleModel.Sub.pow_unit R.T.o, r.reduce_origin_pow_eq_top]
    · exact CompleteValuedLattice.eq_bot_of_val_nonpos ((r.dim_reduction _ Closed2.saturated_bot_growth_rate.1.1
        bot_le).trans Closed2.saturated_bot_growth_rate.2).le
  · have pure := fun i b => (R.upper_ray_saturated_and_growth hQ h.additionLawsExistIff h.pair (hs.1 i) b).1
    rw [integrated_column_dimension_eq_integral, integratedStepDimension, R.scheme_value_eq_integral_growthRate hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [normalizedStepDimension, columnSpan_eq_span_cast, step (hs.1 _)]
    rw [← r.reduce_matrix_span _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.dim_reduction _ (R.spanStep_mem hQ h.additionLawsExistIff h.pair hs b)
          (R.spanStep_le_pow hQ h.additionLawsExistIff h.pair hs b)]
    rfl
theorem importedIsModel.exists_measurable_rep (hQ : ChainClosure Q) (h : importedIsModel Q J Δ) :
    ∃ (M : FiniteRankModel.{0} ℚ) (F : PartitionPath N → M.F), DegreeCompatible Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.approxClosure (stepSet Q F) ι = Set.univ :=
  let ⟨R⟩ := nonempty_realization hQ h h.nestedBound_self
  let ⟨_, _, r⟩ := R.exists_measurable_rep hQ h
  r.exists_restricted_action hQ h

end AuxiliaryTheory
