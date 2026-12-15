/- Reading edition
Develops lattice sum and profile composition rules, relates translated order to joint
measure support, and proves degree additivity and distribution pushforward identities.
-/

module

public import P.Auxiliary.J.JointMeasuresAndFiltrationSums

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2.FiltrationCalculus
variable {L : Type*} [CompleteValuedLattice L]

theorem inf_step_le_step_sum (x y : Filtration2 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (sum2 x y).step (a + b) := by
  rw [step_sum]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem val_sum_le_log_card {x y z : Filtration2 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : sum2 x y ≤ z := fun c => by
  rw [step_sum, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem sum_mono2 {x x' y y' : Filtration2 L} (h : x ≤ x') (h' : y ≤ y') : sum2 x y ≤ sum2 x' y' :=
  val_sum_le_log_card fun a b => (inf_le_inf (h a) (h' b)).trans (inf_step_le_step_sum x' y' a b)

theorem sum_const2 (x : Filtration2 L) (c : ℝ) : sum2 x (const c) = x.translate2 c := by
  refine le_antisymm (val_sum_le_log_card fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [step_const_of_lt h, inf_bot_eq]; exact bot_le
  · have := inf_step_le_step_sum x (const c) (a - c) c
    rwa [step_const_of_le le_rfl, inf_top_eq, sub_add_cancel] at this

theorem sum_translate_left_le (x y : Filtration2 L) (c : ℝ) : sum2 (x.translate2 c) y ≤ (sum2 x y).translate2 c :=
  val_sum_le_log_card fun a b => by
    rw [step_translate, step_translate, ← sub_add_eq_add_sub]
    exact inf_step_le_step_sum x y (a - c) b

theorem sum_translate_left (x y : Filtration2 L) (c : ℝ) : sum2 (x.translate2 c) y = (sum2 x y).translate2 c := by
  refine le_antisymm (sum_translate_left_le x y c) fun a => ?_
  have := sum_translate_left_le (x.translate2 c) y (-c) (a - c)
  rwa [translate_translate, add_neg_cancel, translate_zero, step_translate, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : FrobeniusData φ) (x : Filtration2 L) {a : ℝ}

theorem step_le_step_comp {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem step_comp_of_iff {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (step_le_step_comp h x ((hc c).2 le_rfl))

theorem step_comp_eq_top (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => step_le_step_comp h x (ha b))

theorem step_comp_eq_bot (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem step_comp_inf_le {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [step_comp, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | hNonzero
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, CompleteValuedLattice.inf_iSup_directed dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem comp_id2 (h : FrobeniusData id) (x : Filtration2 L) : comp id h x = x := by
  ext a; exact step_comp_of_iff h x fun _ => Iff.rfl

theorem scale_eq_comp (t : ℝ≥0) (h : FrobeniusData fun a => t * a) (x : Filtration2 L) : scale_transfer_props t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [step_scale, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [step_const_of_le ha, step_comp_eq_top h x fun b => by simpa using ha]
    · rw [step_const_of_lt ha, step_comp_eq_bot h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [step_scale_of_ne_zero ht, step_comp_of_iff h x fun b => (div_le_iff₀' pos).symm]

theorem truncate_eq_comp (A : ℝ≥0) (h : FrobeniusData fun a => max (-A) (min A a)) (x : Filtration2 L) : truncate2 A x = comp _ h x := by
  ext a
  rw [step_truncate]
  split_ifs with h₁ h₂
  · rw [step_comp_eq_top h x fun b => h₁.trans (le_max_left _ _)]
  · rw [step_comp_of_iff h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [step_comp_eq_bot h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem discretize_eq_comp {δ θ : ℝ} (hδ : 0 < δ) (h : FrobeniusData fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : Filtration2 L) :
    discretize δ θ hδ x = comp _ h x := by
  ext a
  rw [step_discretize, step_comp_of_iff h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem ae_fst_le_snd_add_of_le_translate {x y : Filtration2 L} {δ : ℝ} (h : x ≤ y.translate2 δ) : ∀ᵐ p ∂jointMeasure x y,
    p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂jointMeasure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici, ← step_translate, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem integrable_fst (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable one_le_two

theorem integrable_snd (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.2) (jointMeasure x y) :=
  (memLp_snd_jointMeasure x y).integrable one_le_two

theorem degree_eq_integral_fst (x y : Filtration2 L) : x.mean2 = ∫ p, p.1 ∂jointMeasure x y := by
  rw [mean2, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem degree_eq_integral_snd (x y : Filtration2 L) : y.mean2 = ∫ p, p.2 ∂jointMeasure x y := by
  rw [mean2, ← map_snd_jointMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem eq_of_le_of_degree_ge {x y : Filtration2 L} (h : x ≤ y) (hm : y.mean2 ≤ x.mean2) : x = y := by
  have le : ∀ᵐ p ∂jointMeasure x y, p.1 ≤ p.2 := by
    simpa using ae_fst_le_snd_add_of_le_translate (δ := 0) (by rwa [translate_zero])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[jointMeasure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_fst x y) (integrable_snd x y) le]
    refine le_antisymm (integral_mono_ae (integrable_fst x y) (integrable_snd x y) le) ?_
    rwa [← degree_eq_integral_fst, ← degree_eq_integral_snd]
  have hExtendedGroupLawEq : x.extendedGroupLaw = y.extendedGroupLaw := by
    rw [← map_fst_jointMeasure x y, ← map_snd_jointMeasure x y]
    exact Measure.map_congr eq
  ext a
  exact ValuedLattice.eq_of_le_of_val_le (h a) (by rw [← distribution_Ici, ← distribution_Ici, hExtendedGroupLawEq])

theorem degree_sum (x y : Filtration2 L) : (sum2 x y).mean2 = x.mean2 + y.mean2 := by
  rw [mean2, measure_sum, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst x y) (integrable_snd x y), ← degree_eq_integral_fst, ← degree_eq_integral_snd]

theorem distribution_comp {φ : ℝ → ℝ} (h : FrobeniusData φ) (x : Filtration2 L) : (comp φ h x).extendedGroupLaw =
    x.extendedGroupLaw.map φ := by
  have m := h.mono.measurable
  rw [extendedGroupLaw, jointMeasure_comp, extendedGroupLaw, Measure.map_map measurable_fst (by fun_prop),
      Measure.map_map m measurable_fst]
  rfl

theorem integrable_profile {φ : ℝ → ℝ} (h : FrobeniusData φ) (x : Filtration2 L) : Integrable φ x.extendedGroupLaw := by
  have := (memLp_two_id2 (comp φ h x)).integrable one_le_two
  rw [distribution_comp] at this
  exact this.comp_measurable h.mono.measurable

theorem firstMoment_comp {φ : ℝ → ℝ} (h : FrobeniusData φ) (x : Filtration2 L) : (comp φ h x).mean2 = ∫ a, φ a ∂x.extendedGroupLaw := by
  rw [mean2, distribution_comp, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem sum_comp_sum_comp (φ ψ : ℝ → ℝ) (hφ : FrobeniusData φ) (hψ : FrobeniusData ψ) (h : FrobeniusData (φ + ψ)) (V x : Filtration2 L) :
    sum2 (comp φ hφ V) (sum2 (comp ψ hψ V) x) = sum2 (comp (φ + ψ) h V) x := by
  refine (eq_of_le_of_degree_ge (val_sum_le_log_card fun u v => step_comp_inf_le h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (step_le_step_comp hφ V le_rfl) (inf_le_inf_right _ (step_le_step_comp  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (sum2 (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (inf_step_le_step_sum ..)
      _ ≤ (sum2 (comp φ hφ V) (sum2 (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := inf_step_le_step_sum ..
      _ ≤ (sum2 (comp φ hφ V) (sum2 (comp ψ hψ V) x)).step (u + v) :=
        Filtration2.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [degree_sum, firstMoment_comp, Pi.add_apply]
    rw [integral_add (integrable_profile hφ V) (integrable_profile hψ V), add_assoc]

theorem sum_comp_comp (φ ψ : ℝ → ℝ) (hφ : FrobeniusData φ) (hψ : FrobeniusData ψ) (h : FrobeniusData (φ + ψ)) (x : Filtration2 L) :
    sum2 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [sum_const2, translate_zero] using sum_comp_sum_comp φ ψ hφ hψ h x (const 0)

end Filtration2.FiltrationCalculus
end AuxiliaryTheory
