/- Reading edition
Develops total variation estimates, constructs independent uniform box variables, and uses
finite coordinate renamings to couple local random families with approximately equal laws.
-/

module

public import P.Auxiliary.U.UltrafilterScalesAndResidueDistributions
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxes

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

theorem measurable_of_local {α : Type} [MeasurableSpace α] {f : SampleDomain → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem local_coord (n : CoordSlot) : Loc fun ω : SampleDomain => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem measurable_renaming (g : finiteRenamingGroup) : Measurable (g.1 : SampleDomain → SampleDomain) :=
  Measurable.of_eval fun n => measurable_of_local ((local_coord n).rename2 g⁻¹)

theorem map_renaming_eq_self (g : finiteRenamingGroup) : pairConsistencyIndicator.map g.1 = pairConsistencyIndicator := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : SampleDomain => ω ∈ (s : Set CoordSlot).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set CoordSlot).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : pairConsistencyIndicator.real (g.1 ⁻¹' (s : Set CoordSlot).pi t) = pairConsistencyIndicator.real ((s :
      Set CoordSlot).pi t) := PrimeCoordinates.prob_rename g⁻¹ hl
  rw [Measure.map_apply (measurable_renaming g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (box_estimate_of_components z) := PiMeasureBox.box_measure_is_probability z

section Discrete2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem total_variation_nonneg (p q : Measure α) : 0 ≤ totalVariationDistance p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem total_variation_symm (p q : Measure α) : totalVariationDistance p q =
    totalVariationDistance q p := by simp only [totalVariationDistance, abs_sub_comm]
@[simp] theorem total_variation_self (p : Measure α) : totalVariationDistance p p = 0 := by simp [totalVariationDistance]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem abs_sub_le_total_variation (A : Set α) : |p.real A - q.real A| ≤ totalVariationDistance p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem total_variation_triangle : totalVariationDistance p r ≤ totalVariationDistance p q + totalVariationDistance q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le_total_variation p q A) (abs_sub_le_total_variation q r A))
theorem total_variation_map_le (f : α → β) : totalVariationDistance (p.map f) (q.map f) ≤ totalVariationDistance p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact abs_sub_le_total_variation p q _

private theorem measure_le_add_total_variation (A : Set α) : p A ≤ q A + ENNReal.ofReal (totalVariationDistance p q) := by
  have h := (abs_sub_le_iff.1 (abs_sub_le_total_variation p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (total_variation_nonneg p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem prod_real_le_add_total_variations (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (totalVariationDistance p q +
        totalVariationDistance p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (totalVariationDistance p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => measure_le_add_total_variation p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (totalVariationDistance p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => measure_le_add_total_variation p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (total_variation_nonneg _ _), ENNReal.toReal_ofReal (total_variation_nonneg _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem total_variation_prod_le [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    totalVariationDistance (p.prod p') (q.prod q') ≤ totalVariationDistance p q + totalVariationDistance p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := prod_real_le_add_total_variations p q p' q' hA
  have h₂ := prod_real_le_add_total_variations q p q' p' hA
  rw [total_variation_symm q p, total_variation_symm q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem total_variation_pi_le_sum [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : totalVariationDistance (Measure.pi μ) (Measure.pi ν) ≤ ∑ a,
        totalVariationDistance (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], totalVariationDistance (Measure.pi μ) (Measure.pi ν) ≤ ∑ a,
        totalVariationDistance (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := total_variation_map_le (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [PiMeasureBox.map_pi_comp_embedding, PiMeasureBox.map_pi_comp_embedding] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => totalVariationDistance (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := total_variation_map_le ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [PiMeasureBox.map_option_elim_pi, PiMeasureBox.map_option_elim_pi, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((total_variation_prod_le _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem total_variation_le_disagreement {f g : SampleDomain → α} (hf : Loc f) (hg : Loc g) :
    totalVariationDistance (pairConsistencyIndicator.map f) (pairConsistencyIndicator.map g) ≤
        pairConsistencyIndicator.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : SampleDomain → α) (A : Set α), pairConsistencyIndicator.real (f ⁻¹' A) ≤
      pairConsistencyIndicator.real (g ⁻¹' A) + pairConsistencyIndicator.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (measurable_of_local hf) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable_of_local hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end Discrete2

theorem measurable_local_family {σ : Type} {Z : σ → SampleDomain → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => measurable_of_local (h α)

theorem disagreement_family_le_sum {σ : Type} [Fintype σ] (Z Z' : σ → SampleDomain → ℤ) :
    pairConsistencyIndicator.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, pairConsistencyIndicator.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem indepFun_of_indep {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : SampleDomain → α} {g : SampleDomain → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g pairConsistencyIndicator := by
  have hf := measurable_of_local h.1
  have hg := measurable_of_local h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

open Classical in
private theorem map_box_values_eq_pi {τ : Type} [Fintype τ] {w : τ → ℝ} {E : SampleDomain →
    ∀ β, PiMeasureBox.box (w β)} (hE : Uniform2 E) :
    pairConsistencyIndicator.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => box_estimate_of_components (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_of_local (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [PiMeasureBox.box_measure_singleton]
  by_cases hx : ∀ β, x β ∈ PiMeasureBox.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : pairConsistencyIndicator.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

private theorem exists_independent_box_family {σ τ : Type} [Fintype σ] [Fintype τ] {Z : SampleDomain → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → SampleDomain → ℤ, (∀ β, Loc (W β)) ∧ (pairConsistencyIndicator.map (fun ω β => W β ω) =
        Measure.pi fun β => box_estimate_of_components (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z pairConsistencyIndicator := by
  classical
  have : Nonempty (∀ β, PiMeasureBox.box (w β)) := ⟨fun β => ⟨0, PiMeasureBox.zero_mem_box _⟩⟩
  obtain ⟨E, hE, hi⟩ := PrimeCoordinates.exists_nondegenerate_indep (∀ β, PiMeasureBox.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), map_box_values_eq_pi hE, indepFun_of_indep ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e

theorem exists_renaming_coupling {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : SampleDomain → α} (h : Loc f)
    (h' : Loc f') : ∃ g : finiteRenamingGroup, pairConsistencyIndicator.real {ω | rename2 g f ω ≠ f' ω} ≤
        totalVariationDistance (pairConsistencyIndicator.map f) (pairConsistencyIndicator.map f') := by
  obtain ⟨I, hI⟩ := h.pair2 h'
  have d : DependsOn f (I : Set CoordSlot) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set CoordSlot) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := PrimeCoordinates.exists_renaming_mismatch_le d d' (ε :=
      totalVariationDistance (pairConsistencyIndicator.map f) (pairConsistencyIndicator.map f')) fun A => by
    have := abs_sub_le_total_variation (pairConsistencyIndicator.map f) (pairConsistencyIndicator.map f') A
    rw [map_measureReal_apply (measurable_of_local h) MeasurableSet.of_discrete,
      map_measureReal_apply (measurable_of_local h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace GrowthScale
variable {R : GrowthScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_scale_atTop : Tendsto R.J (R.U : Filter ℕ) atTop := R.hIndexJ.mono_left R.hU
theorem tendsto_ultralimit_of_bounded {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.ultralimitFiltration f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem ultralimit_eq_of_tendsto {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.ultralimitFiltration f =
    x := h.limUnder_eq

private theorem tendsto_div_scale_and_budget_bounds {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget z)) ∧ 0 ≤ R.budget z ∧ R.budget z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendsto_scale_atTop.eventually_gt_atTop 0] with i a b hIndexJ
    exact ⟨div_nonneg a hIndexJ.le, (div_le_iff₀ hIndexJ).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget z)) :=
    tendsto_ultralimit_of_bounded (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

theorem AdmissibleLogWidth.nonneg2 {z} (h : R.AdmissibleLogWidth z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem AdmissibleLogWidth.tendsto_pairing {z} (h : R.AdmissibleLogWidth z) : Tendsto (fun i =>
    z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget z)) :=
  (tendsto_div_scale_and_budget_bounds h.nonneg2 h.2.choose_spec.2).1
theorem AdmissibleLogWidth.budget_mem_Ico {z} (h : R.AdmissibleLogWidth z) : 0 ≤ R.budget z ∧ R.budget z < 2 :=
  ⟨(tendsto_div_scale_and_budget_bounds h.nonneg2 h.2.choose_spec.2).2.1,
    (tendsto_div_scale_and_budget_bounds h.nonneg2 h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem admissible_of_tendsto_div_scale {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logSquaredScale i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.AdmissibleLogWidth z ∧ R.budget z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, ultralimit_eq_of_tendsto h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), tendsto_scale_atTop.eventually_gt_atTop 0]
    with i hi hIndexJ
  exact ((div_lt_iff₀ hIndexJ).1 hi).le

private theorem ExpBounded.exists_nonneg_exponential_bound {u : IntegerSequence} (h : R.ExpBounded u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendsto_scale_atTop.eventually_ge_atTop 0] with i hi hIndexJ
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) hIndexJ))

theorem ExpBounded.tendsto_log_div {u : ℕ → ℕ} (h : R.ExpBounded (constantLift u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.budget fun i => Real.log (u i))) ∧ 0 ≤ R.budget fun i => Real.log (u i) := by
  obtain ⟨C, hDefaultNonneg, hC⟩ := h.exists_nonneg_exponential_bound
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, tendsto_scale_atTop.eventually_ge_atTop 0] with i hi hIndexJ
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg hDefaultNonneg hIndexJ
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendsto_div_scale_and_budget_bounds (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem ExpBounded.add {u v : IntegerSequence} (h : R.ExpBounded u) (h' : R.ExpBounded v) : R.ExpBounded (u + v) := by
  obtain ⟨C, hDefaultNonneg, hC⟩ := h.exists_nonneg_exponential_bound
  obtain ⟨D, hD0, hD⟩ := h'.exists_nonneg_exponential_bound
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, tendsto_scale_atTop.eventually_ge_atTop 1] with i hu hWitness hIndexJ
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
theorem ExpBounded.mul {u v : IntegerSequence} (h : R.ExpBounded u) (h' : R.ExpBounded v) : R.ExpBounded (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu hWitness
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem ExpBounded.neg2 {u : IntegerSequence} (h : R.ExpBounded u) : R.ExpBounded (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem exponential_bound_const (c : ℤ) : R.ExpBounded fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [tendsto_scale_atTop.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]

theorem zero_is_small : R.IsInverseScaleError fun _ => 0 := isBigO_zero _ _
theorem IsInverseScaleError.add {δ δ' : ℕ → ℝ} (h : R.IsInverseScaleError δ) (h' : R.IsInverseScaleError δ') :
    R.IsInverseScaleError fun i => δ i + δ' i := IsBigO.add h h'
theorem IsInverseScaleError.const_mul2 {δ : ℕ → ℝ} (h : R.IsInverseScaleError δ) (c : ℝ) : R.IsInverseScaleError fun i =>
    c * δ i := IsBigO.const_mul_left h c
theorem IsInverseScaleError.sum2 {δ : σ → ℕ → ℝ} (h : ∀ α, R.IsInverseScaleError (δ α)) : R.IsInverseScaleError fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem IsInverseScaleError.mono' {δ δ' : ℕ → ℝ} (h : R.IsInverseScaleError δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.IsInverseScaleError δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem IsInverseScaleError.mono {δ δ' : ℕ → ℝ} (h : R.IsInverseScaleError δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i,
    δ i ≤ δ' i) : R.IsInverseScaleError δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem IsInverseScaleError.congr' {δ δ' : ℕ → ℝ} (h : R.IsInverseScaleError δ) (e : ∀ᶠ i in (R.U : Filter ℕ),
    δ i = δ' i) : R.IsInverseScaleError δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem ApproxEqualProcesses.refl2 (Z : IntegerProcess) : R.ApproxEqualProcesses Z Z := by simpa
    [ApproxEqualProcesses] using zero_is_small
theorem ApproxEqualProcesses.symm {Z Z'} (h : R.ApproxEqualProcesses Z Z') : R.ApproxEqualProcesses Z' Z := by simpa only
    [ApproxEqualProcesses, ne_comm] using h
theorem ApproxEqualProcesses.comp {Z Z' : σ → IntegerProcess} (h : ∀ α, R.ApproxEqualProcesses (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.ApproxEqualProcesses (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (IsInverseScaleError.sum2 h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc)) (disagreement_family_le_sum (Z · i) (Z' · i))

theorem ApproxEqualJointLaws.symm {Z Z' : σ → IntegerProcess} (h : R.ApproxEqualJointLaws Z Z') : R.ApproxEqualJointLaws Z' Z :=
  IsInverseScaleError.congr' h (Eventually.of_forall fun _ => total_variation_symm _ _)
theorem close_laws_of_small_disagreement {Z Z' : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.ApproxEqualProcesses (Z α) (Z' α)) : R.ApproxEqualJointLaws Z Z' :=
  (IsInverseScaleError.sum2 h).mono (fun _ => total_variation_nonneg _ _) fun i =>
    (total_variation_le_disagreement (PrimeCoordinates.Loc.stack (l · i)) (PrimeCoordinates.Loc.stack
        (l' · i))).trans (disagreement_family_le_sum (Z · i) (Z' · i))
theorem close_laws_renaming {Z : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties2) :
    R.ApproxEqualJointLaws (fun α => g • Z α) Z := by
  refine zero_is_small.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := pairConsistencyIndicator) (measurable_local_family (l · i)) (measurable_renaming (g i)⁻¹)
  rw [map_renaming_eq_self] at h
  rw [h]
  exact (total_variation_self _).symm

theorem JointBoxLaw.of_close_laws {Z Z' : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.ApproxEqualJointLaws Z Z') : R.JointBoxLaw Z' z :=
  ⟨l', h.2.1, (IsInverseScaleError.add hl.symm h.2.2).mono (fun _ => total_variation_nonneg _ _) fun _ => total_variation_triangle _ _ _⟩
theorem JointBoxLaw.close_laws {Z Z' : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (h' : R.JointBoxLaw Z' z) :
    R.ApproxEqualJointLaws Z Z' :=
  (IsInverseScaleError.add h.2.2 h'.2.2).mono (fun _ => total_variation_nonneg _ _) fun _ =>
    (total_variation_triangle _ _ _).trans_eq (congrArg _ (total_variation_symm _ _))
theorem JointBoxLaw.smul {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (g : ProjectiveVarieties2) :
    R.JointBoxLaw (fun α => g • Z α) z :=
  h.of_close_laws (fun α i => (h.1 α i).rename2 (g i)) (close_laws_renaming h.1 g).symm

theorem JointBoxLaw.map_total_variation_is_small {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => F i fun α =>
        Z α i ω) ((Measure.pi fun α => box_estimate_of_components (z α i)).map (F i)) := by
  refine IsInverseScaleError.mono h.2.2 (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (pairConsistencyIndicator.map fun ω α => Z α i ω) (Measure.pi fun α =>
      box_estimate_of_components (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (measurable_local_family (h.1 · i))] at this

theorem JointBoxLaw.comp {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (e : τ ↪ σ) : R.JointBoxLaw (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [PiMeasureBox.map_pi_comp_embedding, Function.comp_apply] using h.map_total_variation_is_small fun _ x β => x (e β)⟩
theorem JointBoxLaw.coordinate2 {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (α : σ) : R.BoxLaw (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩

theorem BoxLaw.box_total_variation_is_small {Z z} (h : R.BoxLaw Z z) : R.IsInverseScaleError fun i =>
    totalVariationDistance (pairConsistencyIndicator.map (Z i)) (box_estimate_of_components (z i)) := by
  simpa only [PiMeasureBox.map_pi_unit_eval] using JointBoxLaw.map_total_variation_is_small h fun _ x => x ()

theorem box_law_of_small_total_variation {Z : IntegerProcess} {z} (l : ∀ i, Loc (Z i)) (hz : R.AdmissibleLogWidth z)
    (h : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map (Z i))
        (box_estimate_of_components (z i))) : R.BoxLaw Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => total_variation_nonneg _ _) fun i => ?_⟩
  have := total_variation_map_le (pairConsistencyIndicator.map (Z i)) (box_estimate_of_components (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (measurable_of_local (l i)), PiMeasureBox.map_const_unit_pi] at this

theorem BoxLaw.le_ack_five_factorial_add {Z z} (h : R.BoxLaw Z z) : R.ImportedBelow Z fun i => Real.exp (z i) := by
  refine h.box_total_variation_is_small.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := abs_sub_le_total_variation (pairConsistencyIndicator.map (Z i)) (box_estimate_of_components (z i))
      {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (measurable_of_local (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (box_estimate_of_components _),
    PiMeasureBox.box_measure_outside_zero, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem JointBoxLaw.approx_indep_of_other_coords {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (α : σ) (e : τ →
    σ) (he : ∀ β, e β ≠ α) :
    R.ApproxIndependent (Z α) (Z ∘ e) := by
  have h₀ := h.map_total_variation_is_small fun _ x => (x α, fun β => x (e β))
  have h₁ := h.map_total_variation_is_small fun _ x => x α
  have h₂ := h.map_total_variation_is_small fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => total_variation_nonneg _ _) fun i =>
      (total_variation_triangle _ _ _).trans (add_le_add le_rfl ?_)
  rw [PiMeasureBox.map_pi_eval_prod_eq _ α e he, total_variation_symm]
  exact total_variation_prod_le _ _ _ _
theorem ApproxIndependent.comp {Z : IntegerProcess} {V : σ → IntegerProcess} (l : ∀ i, Loc (Z i)) (l' : ∀ α i,
    Loc (V α i)) (h : R.ApproxIndependent Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.ApproxIndependent Z fun β i ω => f β i fun α => V α i ω := by
  refine IsInverseScaleError.mono h (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (pairConsistencyIndicator.map fun ω => (Z i ω, fun α =>
      V α i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_of_local (l i)).prodMk (measurable_local_family (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_local_family (l' · i))] at this
theorem approx_indep_of_indepFun {Z : IntegerProcess} {V : σ → IntegerProcess} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) pairConsistencyIndicator) : R.ApproxIndependent Z V := by
  refine zero_is_small.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_of_local (l i)).aemeasurable
    (measurable_local_family (l' · i)).aemeasurable).1 (h i), total_variation_self]
theorem JointBoxLaw.option {V : σ → IntegerProcess} {v} (h : R.JointBoxLaw V v) {Z z} (hDataZ : R.BoxLaw Z z)
    (hi : R.ApproxIndependent Z V) :
    R.JointBoxLaw (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (IsInverseScaleError.add hi (hDataZ.box_total_variation_is_small.add h.2.2)).mono (fun _ =>
      total_variation_nonneg _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [hDataZ.1 (), h.1 α]
  · rintro (_ | α)
    exacts [hDataZ.2.1 (), h.2.1 α]
  have h₁ := total_variation_map_le (pairConsistencyIndicator.map fun ω => (Z i ω, fun α => V α i ω))
    ((box_estimate_of_components (z i)).prod (Measure.pi fun α => box_estimate_of_components (v α i))) fun c (o :
        Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((measurable_of_local (hDataZ.1 () i)).prodMk (measurable_local_family (h.1 · i))),
    PiMeasureBox.map_option_elim_pi] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((total_variation_triangle _ _ _).trans (add_le_add le_rfl (total_variation_prod_le _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl

theorem exists_renaming_of_close_laws {Z Z' : σ → IntegerProcess} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.ApproxEqualJointLaws Z Z') : ∃ g : ProjectiveVarieties2, ∀ α, R.ApproxEqualProcesses (g • Z α) (Z' α) := by
  choose g hg using fun i => exists_renaming_coupling (PrimeCoordinates.Loc.stack (h · i)) (PrimeCoordinates.Loc.stack (h' · i))
  refine ⟨g, fun α => IsInverseScaleError.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)

private theorem exists_exact_independent_boxes {Z : σ → IntegerProcess} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ →
    ℝ} (hw : ∀ β, R.AdmissibleLogWidth (w β)) :
    ∃ W : τ → IntegerProcess, R.JointBoxLaw W w ∧ (∀ i, pairConsistencyIndicator.map (fun ω β => W β i ω) =
        Measure.pi fun β => box_estimate_of_components (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) pairConsistencyIndicator := by
  choose W hl hEq17 hi using fun i => exists_independent_box_family (PrimeCoordinates.Loc.stack (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, hEq17, hi⟩
  simpa only [hEq17, total_variation_self] using zero_is_small

theorem remove_basic_tensor {Z : σ → IntegerProcess} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.AdmissibleLogWidth w) :
    ∃ W : IntegerProcess, R.BoxLaw W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) pairConsistencyIndicator := by
  obtain ⟨W, hW, -, hi⟩ := exists_exact_independent_boxes h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.coordinate2 (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem exists_independent_box_extension {Z : σ → IntegerProcess} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ →
    ℝ} (hw : ∀ β, R.AdmissibleLogWidth (w β)) :
    ∃ W : τ → IntegerProcess, R.JointBoxLaw W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) pairConsistencyIndicator) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.JointBoxLaw (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.JointBoxLaw (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hEq17, hi⟩ := exists_exact_independent_boxes h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => total_variation_nonneg _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have hMeasurableY := measurable_local_family (hY.1 · i)
  have hMeasurableW := measurable_local_family (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) pairConsistencyIndicator :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := total_variation_map_le (pairConsistencyIndicator.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => box_estimate_of_components (y γ i)).prod (Measure.pi fun β =>
        box_estimate_of_components (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (hMeasurableY.prodMk hMeasurableW), PiMeasureBox.map_sum_elim_pi,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hMeasurableY.aemeasurable hMeasurableW.aemeasurable).1 hind, hEq17] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((total_variation_prod_le _ _ _ _).trans_eq (by rw [total_variation_self, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl

private def coordinateStabilizer (I : Finset CoordSlot) : Subgroup finiteRenamingGroup where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem DisjointCoordinateStabilizers.exists_subgroup {ι : Type} {H : ι → Set ProjectiveVarieties2} (h :
    DisjointCoordinateStabilizers H) (a : ι) :
    ∃ K : Subgroup ProjectiveVarieties2, (K : Set ProjectiveVarieties2) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => coordinateStabilizer (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end GrowthScale

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
