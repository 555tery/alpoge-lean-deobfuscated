/- Reading edition
Proves monotonicity and idempotence of saturation and bounds growth rates by shift
overlaps, by the number of coordinates, and for spans of bounded elements by sums of
component growth rates.
-/

module

public import P.Auxiliary.B.BlockSpansAndShiftedUnitJoins
public import P.Auxiliary.I.IntegratedStepDimension
import P.Auxiliary.S.ShiftOverlapAsymptoticsAndRank
import P.Auxiliary.S.SaturatedColumnSpanGrowthBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GrowthRateBounds
open Closed2 SubmoduleModel.Sub

variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem base_mem_closed : T.o ∈ T.C Unit := SubmoduleModel.Sub.pow_unit T.o ▸ base_pow_mem_closed

omit [Fintype ρ] in
theorem rightInvertible_of_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : HasStandardBasisColumns v) : IsRightInvertible v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem tensorPow_mapVector (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.scale2 t (U.mapVector v) = (T.scale2 t U).mapVector v := shift_map t _ hU

theorem saturate_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.hom_isSaturated S ≤ T.hom_isSaturated S' :=
  saturation_le_of_le_saturated hS (saturation_and_growth_limit hS' ho).1 (le.trans (saturation_and_growth_limit hS' ho).2.1)

theorem saturate_eq_self (h : T.isIntegralSaturated S) : T.hom_isSaturated S = S :=
    le_antisymm (saturation_le_of_le_saturated h.1 h le_rfl) (saturation_and_growth_limit h.1 h.2.1).2.1

theorem shiftOverlap_div_le_growthRate (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.shiftOverlap S φ / φ ≤ T.growthRate (T.hom_isSaturated S) := by
  obtain ⟨pure, le, -⟩ := saturation_and_growth_limit hS ho
  rw [div_le_iff₀' hφ, ← (saturated_iff_growth_eq_mul pure.1 pure.2.1).1 pure φ hφ.le]
  exact LatticeGrowth.shiftOverlap_mono pure.2.1 le hφ.le

theorem growthRate_le_card (ho : S ≤ T.o.pow ρ) : T.growthRate S ≤ Fintype.card ρ :=
  (LatticeGrowth.shiftOverlap_mono le_rfl ho zero_le_one).trans_eq saturated_origin_pow_growth_rate.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.isIntegralSaturated (U i))
include hU

theorem span_le_origin_pow : span_bounded_elements_eq_top v U ≤ T.o.pow ρ :=
    SchemeComparison.matrix_span_le_pow v fun i => (hU i).2.1.trans (SubmoduleModel.Sub.pow_unit _).le

theorem growthRate_saturate_span_le_sum : T.growthRate (T.hom_isSaturated (span_bounded_elements_eq_top v U)) ≤ ∑ i,
    T.growthRate (U i) := by
  have h := SchemeComparison.growth_columnSpan_sub_le_sum_sub v hU (fun _ => saturated_bot_growth_rate.1) fun _ => bot_le
  have e : span_bounded_elements_eq_top v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((SchemeComparison.matrix_span_le_pow v fun _ => le_rfl).trans SubmoduleModel.Sub.pow_bot.le)
  simpa only [e, saturate_eq_self saturated_bot_growth_rate.1, saturated_bot_growth_rate.2, sub_zero] using h

theorem sum_growthRate_le_shiftOverlap [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.growthRate (U (c j)) ≤ T.shiftOverlap (span_bounded_elements_eq_top v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.growthRate (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using growthRate_le_card (hU i).2.1))
  have joinShiftedUnit : T.rel (T.o.pow ρ) (T.joinShiftedUnit φ (span_bounded_elements_eq_top v U)) ≤ ENNReal.ofReal (∑ j,
      φ * (1 - T.growthRate (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← span_one_eq_pow]
    refine (SchemeComparison.rel_columnSpan_le_sum T.toMeasuredSystem 1 _ (V := fun j => T.joinShiftedUnit φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [Closed2.joinShiftedUnit, shift_pow φ base_mem_closed, SubmoduleModel.Sub.pow_unit]
      refine (SubmoduleModel.Sub.map_sup2 _ _ _).trans_le (sup_le_sup ?_ (SchemeComparison.mapVector_le_pow _ _))
      simpa only [hc, Matrix.one_apply, mapVector] using SchemeComparison.mapVector_le_columnSpan v U (c j)
    · have h := saturated_origin_pow_growth_rate.1.rel_le_mul_growth_rate_sub_inf (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, saturated_origin_pow_growth_rate.2, SubmoduleModel.Sub.pow_unit,
          Fintype.card_unit, Nat.cast_one] at h
  have split := LatticeGrowth.rel_shift_unit_split (span_le_origin_pow (v := v) hU) φ
  rw [LatticeGrowth.rel_unit_shift_unit hφ.le, ← LatticeGrowth.ofReal_shiftOverlap (span_le_origin_pow hU) hφ.le] at split
  have real := split.le.trans (add_le_add joinShiftedUnit le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (LatticeGrowth.shiftOverlap_nonneg _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (LatticeGrowth.shiftOverlap_nonneg _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem mapVector_le_of_closedLUB {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.isClosedLUB (Set.range fun b => T.scale2 (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.scale2 (-b) ((A b).mapVector w) ≤ S) : U.mapVector w ≤ S := by
  refine map_le_iff_le_comap2.2 ((h.2.2 _ (T.inf_comap _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (map_le_iff_le_comap2.1 ((tensorPow_mapVector (-b) w (hA b)).ge.trans (le b)))

end AuxiliaryTheory.GrowthRateBounds
