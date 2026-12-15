/- Reading edition
Characterizes saturation by linear growth, establishes asymptotic and dimension formulas
for saturation, and constructs a supremum whose volume equals an integral of growth rates.
-/

module

public import P.Auxiliary.C.ClosedSubmoduleShiftsAndLimits
import P.Auxiliary.V.VolumeOfShiftedFiltrationSuprema
import P.Auxiliary.S.ShiftOverlapAsymptoticsAndRank

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace LatticeGrowth
set_option warn.classDefReducibility false
universe u

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convexOn_growth (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.shiftOverlap S) :=
  LatticeGrowth.convexOn_growth hS ho
private theorem isIntegralSaturated.rel_tensor_origin_eq_mul_growth_rate (h : T.isIntegralSaturated S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.scale2 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.growthRate S) :=
  (rel_shift_unit_eq_self_of_saturated h hφ).trans (rel_self_shift_eq_mul_growthRate h hφ)
private theorem real_measure_nonneg (S : T.Sub ι) : 0 ≤ T.growthRate S := ENNReal.toReal_nonneg
private theorem saturated_of_linear_growth (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ} (h : ∀ φ, 0 ≤ φ → T.shiftOverlap S φ = φ * r) :
    T.isIntegralSaturated S := by
  have hr : rho2 T S = r := tendsto_nhds_unique (tendsto_shiftOverlap_div hS ho)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => ?_⟩
  have le : T.scale2 t S ≤ S ⊓ T.scale2 t (T.o.pow ι) := le_inf (T.pow_le_pow_of_le t ht S hS)
      ((shift_le_shift_iff t hS base_pow_mem_closed).2 ho)
  have e := T.rel_add le inf_le_left
  rw [T.rel_refl, rel_self_shift_eq_mul_rho hS ho ht, ← ofReal_shiftOverlap ho ht, h t ht, hr] at e
  exact le_antisymm (T.strict ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [← e, add_zero]))) le
theorem saturated_iff_growth_eq_mul (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.isIntegralSaturated S ↔ ∀ φ, 0 ≤ φ → T.shiftOverlap S φ = φ * T.growthRate S :=
  ⟨fun h φ hφ => by rw [shiftOverlap, h.rel_tensor_origin_eq_mul_growth_rate hφ,
      ENNReal.toReal_ofReal (mul_nonneg hφ (real_measure_nonneg S))],
    saturated_of_linear_growth hS ho⟩
theorem saturated_origin_pow_growth_rate : T.isIntegralSaturated (T.o.pow ι) ∧ T.growthRate (T.o.pow ι) = Fintype.card ι :=
  ⟨⟨base_pow_mem_closed, le_rfl, fun t ht => inf_eq_right.2 (T.pow_le_pow_of_le t ht _ base_pow_mem_closed)⟩, by
    rw [growthRate, rel_unit_shift_unit zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]⟩
theorem saturated_bot_growth_rate : T.isIntegralSaturated (⊥ : T.Sub ι) ∧ T.growthRate (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun t _ => by rw [bot_inf_eq, shift_bot]⟩, by
    rw [growthRate, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]⟩
theorem isIntegralSaturated.inf2 (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') : T.isIntegralSaturated (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [shift_inf t h.1 h'.1, ← h.2.2 t ht, ← h'.2.2 t ht, inf_inf_distrib_right]⟩
theorem isIntegralSaturated.inf_comap (h : T.isIntegralSaturated S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.isIntegralSaturated B) :
    T.isIntegralSaturated (S ⊓ B.comap2 g) := by
  refine ⟨T.inf_comap g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.scale2 t (T.o.pow ι) ≤ (T.scale2 t (T.o.pow κ)).comap2 g := by
    rw [← SubmoduleModel.Sub.map_le_iff_le_comap2, ← shift_map t g base_pow_mem_closed]
    exact (shift_le_shift_iff t (T.mapMem g _ base_pow_mem_closed) base_pow_mem_closed).2 (map_le_pow_of_le g le_rfl)
  rw [shift_inf_comap t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, SubmoduleModel.Sub.comap_inf2, ← inf_assoc, inf_right_comm S,
    inf_eq_left.2 (inf_le_left.trans (inf_le_right.trans le))]
theorem isIntegralSaturated.blockSum (h : T.isIntegralSaturated S) {B : T.Sub κ} (hB : T.isIntegralSaturated B) :
    T.isIntegralSaturated (S.blockSum B) ∧ T.growthRate (S.blockSum B) = T.growthRate S + T.growthRate B := by
  have e : ∀ t, T.scale2 t (T.o.pow (ι ⊕ κ)) = (T.scale2 t (T.o.pow ι)).blockSum (T.scale2 t (T.o.pow κ)) := fun t => by
    rw [SubmoduleModel.Sub.pow_sum_eq_block_sum, shift_blockSum t base_pow_mem_closed base_pow_mem_closed]
  refine ⟨⟨T.sumMem S h.1 B hB.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [SubmoduleModel.Sub.pow_sum_eq_block_sum]
    exact SubmoduleModel.Sub.prod_mono2 h.2.1 hB.2.1
  · rw [e, SubmoduleModel.Sub.prod_inf_prod, h.2.2 t ht, hB.2.2 t ht, shift_blockSum t h.1 hB.1]
  · rw [growthRate, e, T.rel_blockSum, ENNReal.toReal_add (rel_tensor_pow_ne_top h.2.1 zero_le_one)
      (rel_tensor_pow_ne_top hB.2.1 zero_le_one), growthRate, growthRate]
private theorem isIntegralSaturated.rel_eq_mul_growth_rate_sub_of_le (h : T.isIntegralSaturated S) (h' :
    T.isIntegralSaturated S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.joinShiftedUnit φ S') = ENNReal.ofReal (φ * (T.growthRate S - T.growthRate S')) := by
  have e := rel_shift_unit_split le φ
  rw [h.rel_tensor_origin_eq_mul_growth_rate hφ, h'.rel_tensor_origin_eq_mul_growth_rate hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (real_measure_nonneg S')), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem isIntegralSaturated.eq_of_le_of_growth_rate_ge (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S')
    (le : S ≤ S') (e : T.growthRate S' ≤ T.growthRate S) : S = S' :=
  le_antisymm le <| le_of_le_joinShiftedUnit h'.1 h.1 fun φ => T.strict <| by
    rw [h'.rel_eq_mul_growth_rate_sub_of_le h le φ.cast_nonneg]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e))
theorem isIntegralSaturated.rel_tensor_self (h : T.isIntegralSaturated S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale2 t S) = ENNReal.ofReal (t * T.growthRate S) := rel_self_shift_eq_mul_growthRate h ht
theorem isIntegralSaturated.rel_le_mul_growth_rate_sub_inf (h : T.isIntegralSaturated S) (h' :
    T.isIntegralSaturated S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.joinShiftedUnit φ S') ≤ ENNReal.ofReal (φ * (T.growthRate S - T.growthRate (S ⊓ S'))) :=
  (T.rel_anti_right S (sup_le_sup_right inf_le_right _)).trans_eq (h.rel_eq_mul_growth_rate_sub_of_le (h.inf2 h') inf_le_left hφ)

private theorem saturation_lub_and_rel_tendsto (hS : S ∈ T.C ι) :
    T.isClosedLUB (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.scale2 (-t) S) (T.hom_isSaturated S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.hom_isSaturated S) (T.joinShiftedUnit φ (T.o.pow ι ⊓ T.scale2 (-t) S))) atTop (𝓝 0) :=
  closedSup_monotone_tendsto (fun _ => (T.C ι).inf_mem base_pow_mem_closed (T.tensorPow_mem _ S hS))
    (fun _ _ h => inf_le_inf_left _ (shift_antitone (neg_le_neg (NNReal.coe_le_coe.2 h)) hS)) base_pow_mem_closed fun _ => inf_le_left
private theorem rel_saturation_tensor_origin (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.hom_isSaturated S) (T.scale2 φ (T.o.pow ι)) = T.rel S (T.scale2 φ S) := by
  have lim := ((saturation_lub_and_rel_tendsto hS).2 φ).add ((tendsto_shiftIncrement hS ho hφ).comp
      (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) lim
  rw [Function.comp_apply, shiftIncrement_eq_rel_neg_shift hS]
  exact rel_shift_unit_split ((saturation_lub_and_rel_tendsto hS).1.2.1 _ ⟨t, rfl⟩) φ
private theorem growth_rate_saturation_eq_increment (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.growthRate (T.hom_isSaturated S) = rho2 T S := by
  rw [growthRate, rel_saturation_tensor_origin hS ho zero_le_one, rho2]
theorem saturation_and_growth_limit (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.isIntegralSaturated (T.hom_isSaturated S) ∧
    S ≤ T.hom_isSaturated S ∧
    Tendsto (fun φ => T.shiftOverlap S φ / φ) atTop (𝓝 (T.growthRate (T.hom_isSaturated S))) := by
  obtain ⟨mem, up, least⟩ := (saturation_lub_and_rel_tendsto hS).1
  refine ⟨saturated_of_linear_growth mem (least _ base_pow_mem_closed (Set.forall_mem_range.2 fun _ => inf_le_left)) (r := rho2 T S)
    fun φ hφ => ?_, le_trans ?_ (up _ ⟨0, rfl⟩), growth_rate_saturation_eq_increment hS ho ▸ tendsto_shiftOverlap_div hS ho⟩
  · rw [shiftOverlap, rel_saturation_tensor_origin hS ho hφ, rel_self_shift_eq_mul_rho hS ho hφ,
      ENNReal.toReal_ofReal (mul_nonneg hφ (rho_nonneg S))]
  · simpa only [NNReal.coe_zero, neg_zero, shift_zero hS, le_inf_iff, le_refl, and_true] using ho
theorem saturation_le_of_le_saturated (hS : S ∈ T.C ι) (h' : T.isIntegralSaturated S') (le : S ≤ S') : T.hom_isSaturated S ≤ S' := by
  refine (saturation_lub_and_rel_tendsto hS).1.2.2 S' h'.1 (Set.forall_mem_range.2 fun t => ?_)
  have ht := T.tensorPow_mem (-t) S hS
  rw [← shift_le_shift_iff t ((T.C ι).inf_mem base_pow_mem_closed ht) h'.1, shift_inf t base_pow_mem_closed ht,
      ← shift_add5 _ _ hS, add_neg_cancel,
    shift_zero hS, ← h'.2.2 t t.2, inf_comm]
  exact inf_le_inf_right _ le
theorem saturation_inf (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.hom_isSaturated (S ⊓ S') = T.hom_isSaturated S ⊓ T.hom_isSaturated S' := by
  obtain ⟨p, le, -⟩ := saturation_and_growth_limit hS ho
  obtain ⟨p', le', -⟩ := saturation_and_growth_limit hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (saturation_and_growth_limit hi (inf_le_left.trans ho)).1.eq_of_le_of_growth_rate_ge (p.inf2 p')
      (saturation_le_of_le_saturated hi (p.inf2 p') (inf_le_inf le le')) ?_
  have e := rho_sup_add_rho_inf p.1 p.2.1 p'.1 p'.2.1
  rw [← growthRate_eq_rho p, ← growthRate_eq_rho p', growth_rate_saturation_eq_increment hS ho,
      growth_rate_saturation_eq_increment hS' ho', ← rho_sup_add_rho_inf hS ho hS' ho'] at e
  rw [growth_rate_saturation_eq_increment hi (inf_le_left.trans ho), growthRate_eq_rho (p.inf2 p')]
  linarith [rho_mono ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem p.1 p'.1) (sup_le p.2.1 p'.2.1) (sup_le_sup le le')]
theorem saturation_map_saturation (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.hom_isSaturated ((T.hom_isSaturated S).map g) = T.hom_isSaturated (S.map g) := by
  obtain ⟨p, le, -⟩ := saturation_and_growth_limit hS ho
  obtain ⟨q, le', -⟩ := saturation_and_growth_limit (T.mapMem g _ p.1) (map_le_pow_of_le g p.2.1)
  have hg := T.mapMem g S hS
  refine ((saturation_and_growth_limit hg (map_le_pow_of_le g ho)).1.eq_of_le_of_growth_rate_ge q
      (saturation_le_of_le_saturated hg q ((SubmoduleModel.Sub.map_mono2 g le).trans le')) ?_).symm
  have e := rho_eq_map_add_inf_ker g p.1 p.2.1
  rw [← growthRate_eq_rho p, growth_rate_saturation_eq_increment hS ho, rho_eq_map_add_inf_ker g hS ho] at e
  rw [growth_rate_saturation_eq_increment hg (map_le_pow_of_le g ho), growth_rate_saturation_eq_increment
      (T.mapMem g _ p.1) (map_le_pow_of_le g p.2.1)]
  linarith [rho_mono (inf_ker_mem g hS) (inf_ker_mem g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ le)]
theorem growth_rate_saturation_rank_nullity (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.growthRate (T.hom_isSaturated S) = T.growthRate (T.hom_isSaturated (S.map g)) + T.growthRate (T.hom_isSaturated (S ⊓
        SubmoduleModel.Sub.comap2 g ⊥)) := by
  rw [growth_rate_saturation_eq_increment hS ho, growth_rate_saturation_eq_increment (T.mapMem g S hS)
      (map_le_pow_of_le g ho), growth_rate_saturation_eq_increment (inf_ker_mem g hS) (inf_le_left.trans ho),
    rho_eq_map_add_inf_ker g hS ho]
theorem growth_rate_saturation_modular (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.growthRate (T.hom_isSaturated (S ⊔ S')) + T.growthRate (T.hom_isSaturated (S ⊓ S')) =
        T.growthRate (T.hom_isSaturated S) + T.growthRate (T.hom_isSaturated S') := by
  rw [growth_rate_saturation_eq_increment hS ho, growth_rate_saturation_eq_increment hS' ho',
      growth_rate_saturation_eq_increment ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    growth_rate_saturation_eq_increment ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho), rho_sup_add_rho_inf hS ho hS' ho']

theorem exists_lub_volume_eq_integral {A : ℝ → T.Sub ι} (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.isClosedLUB (Set.range fun b => T.scale2 (-b) (A b)) n ∧
      T.toMeasuredLattice.volume3 n = ∫ b, (T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  LatticeGrowth.exists_lub_volume_eq_integral hA anti int
set_option linter.unusedVariables false in
theorem isLUB_of_tensor_lub_of_top {A : ℝ → T.Sub ι} (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.isClosedLUB (Set.range fun b => T.scale2 (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.scale2 (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := exists_lub_directed (Set.forall_mem_range.2 fun b => T.tensorPow_mem (-b) _ (hA b).1)
    (φ := -b) ⟨b, by rw [← hb]⟩ hn h.2.1
  exact ⟨h.2.1, fun U hU => (h.2.2 N (T.closure3 ι hN) lub.1).trans (lub.2 hU)⟩
end Closed2

end AuxiliaryTheory
