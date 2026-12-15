/- Reading edition
Characterizes cancellation for opposite filtrations by valuation inequalities and
decompositions at atomless levels, then proves closure under lattice operations and
compatible reparametrizations.
-/

module

public import P.Filtrations.O.OppositeFiltrationJointLaws

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

variable {x x' : Filtration2 L}

theorem compatible_iff_inner_add_eq_zero (h : IsOpposite x x') (z : Filtration2 L) : CancelsOnSteps x x' z ↔
    pairing2 z x + pairing2 z x' = 0 := by
  have split : ∀ a, (pairing2 (indicator2 (z.step a)) x - if a ≤ 0 then x.mean2 else 0) +
      (pairing2 (indicator2 (z.step a)) x' - if a ≤ 0 then x'.mean2 else 0) =
      pairing2 (indicator2 (z.step a)) x + pairing2 (indicator2 (z.step a)) x' := fun a => by
    rw [firstMoment_eq_neg h]
    split_ifs <;> ring
  have int : Integrable fun a => pairing2 (indicator2 (z.step a)) x + pairing2 (indicator2 (z.step a)) x' :=
    ((integrable_centered_inner_step z x).add (integrable_centered_inner_step z x')).congr (.of_forall split)
  have hGramAddIntegral : pairing2 z x + pairing2 z x' = ∫ a, (pairing2 (indicator2 (z.step a)) x + pairing2
      (indicator2 (z.step a)) x') := by
    rw [inner_eq_integral_centered_step z x, inner_eq_integral_centered_step z x',
        ← integral_add (integrable_centered_inner_step z x) (integrable_centered_inner_step z x')]
    simp only [split]
  rw [hGramAddIntegral]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := ae_eq_of_ae_le_integral_ge int (integrable_zero ..) (.of_forall fun a => inner_add_nonpos_of_box_eq_zero h _) (by simp [e])
  exact eq_of_ae_eq_of_tendsto_left ae ((tendsto_gram_indicator_step_left z x a).add (tendsto_gram_indicator_step_left z x' a))
    tendsto_const_nhds

private theorem gram_boolIndicator_add_eq_integral (x x' : Filtration2 L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    pairing2 (indicator2 S) x + pairing2 (indicator2 S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := integrable_centered_val_inf_step S x
  have hCompNeg := (integrable_centered_val_inf_step S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add hCompNeg).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int hCompNeg, inner_indicator_eq_integral, inner_indicator_eq_integral,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem val_sup_inf_steps_of_no_atom (h : IsOpposite x x') (S : L) {a : ℝ} (ha : x.extendedGroupLaw {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← ValuedLattice.val_sup_add_val_inf2, ← inf_inf_distrib_left, (isCompl_step_of_no_atom2 h ha).inf_eq_bot,
      inf_bot_eq, CompleteValuedLattice.val_bot, add_zero]

theorem isCellSplit_iff_val_le (h : IsOpposite x x') (S : L) :
    IsCellSplit x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := gram_boolIndicator_add_eq_integral x x' S
  refine ⟨fun k a => ?_, fun k => (inner_add_nonpos_of_box_eq_zero h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [ae_law_singleton_zero x] with b hb
    rw [← val_sup_inf_steps_of_no_atom h S hb]
    exact sub_nonpos.2 (val_mono (sup_le inf_le_left inf_le_left))
  have ae := ae_eq_of_ae_le_integral_ge int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine le_of_ae_le_of_tendsto_left ?_ tendsto_const_nhds ((tendsto_val_inf_step_left S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := val_mono (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

theorem isCellSplit_iff (h : IsOpposite x x') (S : L) : IsCellSplit x x' S ↔
    ∀ a, x.extendedGroupLaw {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (inner_add_nonpos_of_box_eq_zero h _).antisymm ?_⟩
  · refine (ValuedLattice.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) ?_).symm
    rw [val_sup_inf_steps_of_no_atom h S ha]
    exact (isCellSplit_iff_val_le h S).1 k a
  · rw [(gram_boolIndicator_add_eq_integral x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_law_singleton_zero x] with a ha
    rw [← val_sup_inf_steps_of_no_atom h S ha, ← k a ha, sub_self]
    rfl

theorem isCellSplit_sup_inf (h : IsOpposite x x') {S T : L} (hS : IsCellSplit x x' S) (hT : IsCellSplit x x' T) :
    IsCellSplit x x' (S ⊔ T) ∧ IsCellSplit x x' (S ⊓ T) := by
  have h₁ := inner_indicator_supermodular x S T
  have h₂ := inner_indicator_supermodular x' S T
  have h₃ := inner_add_nonpos_of_box_eq_zero h (indicator2 (S ⊔ T))
  have h₄ := inner_add_nonpos_of_box_eq_zero h (indicator2 (S ⊓ T))
  simp only [IsCellSplit] at *
  constructor <;> linarith

theorem compatible_elements_closed (h : IsOpposite x x') : IsCellSplit x x' ⊥ ∧ IsCellSplit x x' ⊤ ∧
    SupClosed {S | IsCellSplit x x' S} ∧ InfClosed {S | IsCellSplit x x' S} ∧
    ValuedLattice.valClosure {S | IsCellSplit x x' S} ⊆ {S | IsCellSplit x x' S} := by
  refine ⟨by simp [IsCellSplit, indicator_bot], by simp [IsCellSplit, inner_indicator_top, firstMoment_eq_neg h],
    fun _ hS _ hT => (isCellSplit_sup_inf h hS hT).1, fun _ hS _ hT => (isCellSplit_sup_inf h hS hT).2, fun S hS => ?_⟩
  refine (isClosed_compatible x x').closure_subset (a := indicator2 S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨indicator2 T, hT, by rwa [dist_indicator_eq_sqrt_dist, Real.sqrt_lt' hε]⟩

private theorem val_le_add_of_split_step_bounds (h : IsOpposite x x') {S A B : L} (hS : IsCellSplit x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (val_mono (inf_le_inf_left S hA)) _)
  refine le_of_ae_le_of_tendsto_left (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((tendsto_val_inf_step_left S x t).add_const _)
  exact ((isCellSplit_iff_val_le h S).1 hS c).trans (add_le_add_right (val_mono (inf_le_inf_left S (hB c hc))) _)

theorem compatible_element_comp (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : FrobeniusData φ) (hφ' : FrobeniusData fun a => -φ (-a))
    {S : L} (hS : IsCellSplit x x' S) : IsCellSplit (Filtration2.comp φ hφ x) (Filtration2.comp _ hφ' x') S := by
  refine (isCellSplit_iff_val_le (isOpposite_comp_reflected h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (Filtration2.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (Filtration2.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (val_nonneg _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (Filtration2.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (val_nonneg _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact val_le_add_of_split_step_bounds h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact val_le_add_of_split_step_bounds ((box_comm _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end AuxiliaryTheory.Filtration2.FiltrationGeometry
