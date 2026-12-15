/- Reading edition
Studies antitone lattice-valued step functions reaching top and bottom, proving
integrability of value profiles, integral formulas for relative values, density of
finite-range filtrations, and truncation properties.
-/

module

public import P.Auxiliary.F.FiltrationRelativeIntegralBounds
public import P.Auxiliary.F.FiltrationTruncationGeometry

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L] {s s' : ℝ → L} {x y : Filtration2 L}

structure IsBoundedStep (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem SupportedIn.toBoundedStep {R : ℝ} (h : SupportedIn x R) : IsBoundedStep x.step :=
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem boundedStep_of_finite_range (h : (range x.step).Finite) : IsBoundedStep x.step :=
  let ⟨_, hR⟩ := exists_bound_of_finite_range h
  hR.toBoundedStep

theorem IsBoundedStep.exists_radius (h : IsBoundedStep s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem IsBoundedStep.sub2 (h : IsBoundedStep s) (c : ℝ) : IsBoundedStep fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem IsBoundedStep.inf2 (h : IsBoundedStep s) (h' : IsBoundedStep s') : IsBoundedStep fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.exists_radius
  obtain ⟨R', -, hLowMul, -⟩ := h'.exists_radius
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), hLowMul _ (min_le_right _ _), inf_idem]

theorem IsBoundedStep.sup2 (h : IsBoundedStep s) (h' : IsBoundedStep s') : IsBoundedStep fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.exists_radius
  obtain ⟨R', -, -, hUpper9⟩ := h'.exists_radius
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), hUpper9 _ (le_max_right _ _), sup_idem]

def level2 (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then mass2 L else 0

theorem IsBoundedStep.integrable_profile (h : IsBoundedStep s) : Integrable (level2 s) := by
  obtain ⟨R, hR, low, high⟩ := h.exists_radius
  have h₁ : Antitone fun a => val (s a) := fun a b e => ValuedLattice.val_mono (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then mass2 L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, CompleteValuedLattice.total_nonneg, le_rfl]
  have int : IntegrableOn (level2 s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [level2, low a (not_le.1 h).le, ite_eq_left (by linarith), mass2, sub_self]
  · rw [level2, high a (not_le.1 h).le, ite_eq_right (by linarith), CompleteValuedLattice.val_bot, sub_self]

theorem rel_eq_profile_inf (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = level2 s a - level2 (fun a => s a ⊓ s' a) a := by
  rw [rel, level2, level2]; ring

theorem rel_eq_profile_sup (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = level2 (fun a => s a ⊔ s' a) a - level2 s' a := by
  rw [rel_eq_val_sup_sub, level2, level2]; ring

theorem IsBoundedStep.integrable_rel (h : IsBoundedStep s) (h' : IsBoundedStep s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [rel_eq_profile_inf s s']
  exact h.integrable_profile.sub (h.inf2 h').integrable_profile

theorem IsBoundedStep.integral_rel_inf (h : IsBoundedStep s) (h' : IsBoundedStep s') :
    ∫ a, rel (s a) (s' a) = (∫ a, level2 s a) - ∫ a, level2 (fun a => s a ⊓ s' a) a := by
  simp only [rel_eq_profile_inf s s']
  exact integral_sub h.integrable_profile (h.inf2 h').integrable_profile

theorem IsBoundedStep.integral_rel_sup (h : IsBoundedStep s) (h' : IsBoundedStep s') :
    ∫ a, rel (s a) (s' a) = (∫ a, level2 (fun a => s a ⊔ s' a) a) - ∫ a, level2 s' a := by
  simp only [rel_eq_profile_sup s s']
  exact integral_sub (h.sup2 h').integrable_profile h'.integrable_profile

theorem zero_bounded : SupportedIn (0 : Filtration2 L) 0 :=
  ⟨fun a ha => step_const_of_le (by simpa using ha), fun _ ha => step_const_of_lt ha⟩

theorem integral_profile_zero : ∫ a, level2 (0 : Filtration2 L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [level2, zero_step, ite_eq_left h.le, ite_eq_left h, mass2, sub_self, Pi.zero_apply]
  · rw [level2, zero_step, ite_eq_right h.not_ge, ite_eq_right h.not_gt, CompleteValuedLattice.val_bot, sub_self, Pi.zero_apply]

theorem IsBoundedStep.state_comparison_of_same_subset (h : IsBoundedStep x.step) : x.mean2 = ∫ a, level2 x.step a := by
  have h₀ : IsBoundedStep (0 : Filtration2 L).step := zero_bounded.toBoundedStep
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointMeasure x 0) := (integrable_fst x 0).sub (integrable_snd x 0)
  have pos := integral_pos_sub_eq_integral_rel x 0
  have neg := integral_pos_sub_eq_integral_rel 0 x
  rw [jointMeasure_swap x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.integral_rel_inf h,
    integral_profile_zero] at neg
  rw [h.integral_rel_inf h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂jointMeasure x 0 = x.mean2 := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (integrable_fst x 0) (integrable_snd x 0), ← degree_eq_integral_fst, ← degree_eq_integral_snd,
        first_moment_eq_zero2, sub_zero]
  have hNegDiffPosIntegrable : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (jointMeasure x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part hNegDiffPosIntegrable, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : Filtration2 L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem IsBoundedStep.integrableOn_pair (hx : IsBoundedStep x.step) (hy : IsBoundedStep y.step) :
    IntegrableOn (shiftOverlap x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.exists_radius
  obtain ⟨R', hR', hLowMul, hUpper9⟩ := hy.exists_radius
  have hXSupported : SupportedIn x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have hYSupported : SupportedIn y (R + R') := ⟨fun a ha => hLowMul a (by linarith), fun a ha => hUpper9 a (by linarith)⟩
  have anti : Antitone (shiftOverlap x y) := fun r r' e =>
    integral_mono (hx.integrable_rel (hy.sub2 r')) (hx.integrable_rel (hy.sub2 r)) fun a =>
      rel_anti_right _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * mass2 L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (shiftOverlap_nonneg x y r)]
  refine shiftOverlap_le_indicator hXSupported hYSupported (fun a => ?_) hr
  rw [rel]
  linarith [CompleteValuedLattice.val_le_total (x.step a), CompleteValuedLattice.val_nonneg (x.step a ⊓ y.step a)]

theorem ae_locally_const (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => ValuedLattice.val_mono (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact eq_of_le_of_val_le (x.anti h) e.ge
  · exact (eq_of_le_of_val_le (x.anti h) e.le).symm

theorem dense_finite_range : Dense {y : Filtration2 L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := exists_finite_approx x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem finite_range_shift (hx : (range x.step).Finite) (c : ℝ) : (range (x.translate2 c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem finite_range_zero : (range (0 : Filtration2 L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [zero_step]; split_ifs <;> simp)

theorem finite_range_smul (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul2]; exact finite_range_zero
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (smul_step_of_ne_zero ht x a).symm⟩)

theorem isometry_shift (c : ℝ) : Isometry fun x : Filtration2 L => x.translate2 c :=
  Isometry.of_dist_eq fun x y => dist_translate_translate x y c

theorem continuous_degree : Continuous (mean2 : Filtration2 L → ℝ) := by
  have e : (mean2 : Filtration2 L → ℝ) = fun x => pairing2 (const 1) x := funext fun x => by rw [inner_const_left, one_mul]
  rw [e]
  exact continuous_inner2.comp (Continuous.prodMk_right _)

theorem truncation_zero : (0 : Filtration2 L).center2 = 0 := by rw [center2, first_moment_eq_zero2, neg_zero, translate_zero]

theorem truncation_smul (t : ℝ≥0) (x : Filtration2 L) : (t • x).center2 = t • x.center2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul2, MetricCone.zero_smul2, truncation_zero]
  · ext a
    rw [center2, center2, step_translate, smul_step_of_ne_zero ht, smul_step_of_ne_zero ht, step_translate, degree_smul]
    congr 1
    field_simp

end Filtration2
end AuxiliaryTheory
