/- Reading edition
Shows that an antitone left-continuous step function whose values match the upper tails of
a finite measure with square-integrable identity is a filtration, plus sequential
descriptions of left infima.
-/

module

public import P.Auxiliary.F.FiltrationsOnValuedLattices

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Ultralimit3

theorem integrable_mul_abs_tail {μ : Measure ℝ} [IsFiniteMeasure μ]
    (int : Integrable (fun a : ℝ => a ^ 2) μ) :
    IntegrableOn (fun t => t * μ.real {a | t ≤ |a|}) (Ioi 0) := by
  have hanti : Antitone fun t : ℝ => μ.real {a | t ≤ |a|} := fun u t hut =>
    measureReal_mono fun a => hut.trans
  refine ⟨(measurable_id.mul hanti.measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t (ht : 0 < t) => mul_nonneg ht.le measureReal_nonneg)).2 ?_⟩
  have lhs : ∫⁻ a, ENNReal.ofReal (|a| ^ (2:ℝ)) ∂μ < ⊤ := by
    simpa [Real.rpow_two, sq_abs] using
      (hasFiniteIntegral_iff_ofReal (.of_forall sq_nonneg)).1 int.2
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (.of_forall abs_nonneg)
    continuous_abs.measurable.aemeasurable two_pos] at lhs
  refine lt_of_le_of_lt (le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 one_le_two))) lhs
  rw [ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

variable {L : Type*} [CompleteValuedLattice L]

theorem isFiltration_of_measure_tail {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (s a))
    (hm : μ.real univ = mass2 L)
    (int : Integrable (fun a : ℝ => a ^ 2) μ) : IsFiltration s := by
  have hValAntitone : Antitone fun a => val (s a) := fun a b hab => ValuedLattice.val_mono (anti hab)
  refine ⟨anti, left, CompleteValuedLattice.eq_top_of_total_le ?_, CompleteValuedLattice.eq_bot_of_val_nonpos ?_, ?_, ?_⟩
  · exact hm ▸ le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp
      (tendsto_measure_Ici_atBot μ)) fun a => (h a).le.trans (ValuedLattice.val_mono (le_iSup s a))
  · have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (μ := μ) (fun i => measurableSet_Ici.nullMeasurableSet)
        antitone_Ici ⟨0, measure_ne_top μ _⟩)
    rw [show (⋂ n : ℝ, Ici n) = ∅ from
      eq_empty_of_forall_notMem fun x hx => (lt_add_one x).not_ge (mem_iInter.1 hx (x + 1)),
      measure_empty, ENNReal.toReal_zero] at lim
    exact ge_of_tendsto' lim fun a => (ValuedLattice.val_mono (iInf_le s a)).trans (h a).ge
  · refine (integrable_mul_abs_tail int).mono' (measurable_id.mul hValAntitone.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    rw [← h, Real.norm_of_nonneg (mul_nonneg ht.le measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono fun a (ha : t ≤ a) => ha.trans (le_abs_self a)) ht.le
  · have tail := IntegrableOn.comp_neg_Iio (μ := volume) (c := (0:ℝ))
      (f := fun t => t * μ.real {a | t ≤ |a|}) (by rw [neg_zero]; exact integrable_mul_abs_tail int)
    refine Integrable.mono' tail
      (measurable_id.mul (measurable_const.sub hValAntitone.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun t (ht : t < 0) => ?_)
    have hle : mass2 L - val (s t) ≤ μ.real {a | -t ≤ |a|} := by
      rw [← hm, ← h, sub_le_iff_le_add]
      refine (measureReal_mono fun x _ => ?_).trans (measureReal_union_le _ _)
      exact (le_or_gt t x).symm.imp (fun hx => (neg_lt_neg hx).le.trans (neg_le_abs x)) id
    have := CompleteValuedLattice.val_le_total (s t)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem iInf_Iio_eq_iInf_seq {α : Type*} [CompleteLattice α] {s : ℝ → α} (anti : Antitone s) (a : ℝ) :
    ⨅ b ∈ Iio a, s b = ⨅ n : ℕ, s (a - 1 / (n + 1)) := by
  refine le_antisymm
    (le_iInf fun n => iInf₂_le _ (mem_Iio.2 (sub_lt_self a Nat.one_div_pos_of_nat)))
    (le_iInf₂ fun b (hb : b < a) => ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hb)
  exact (iInf_le _ n).trans (anti (by linarith))

theorem iInf_Iio_eq_iInf_Iio_Iio {α : Type*} [CompleteLattice α] (s : ℝ → α) (a : ℝ) :
    ⨅ b ∈ Iio a, s b = ⨅ b ∈ Iio a, ⨅ c ∈ Iio b, s c := by
  refine le_antisymm (le_iInf₂ fun b hb =>
    le_iInf₂ fun c hc => iInf₂_le c (mem_Iio.2 (lt_trans hc hb)))
    (le_iInf₂ fun b hb => ?_)
  obtain ⟨c, hbc, hca⟩ := exists_between hb
  exact (iInf₂_le c hca).trans (iInf₂_le b hbc)

end AuxiliaryTheory.Ultralimit3
