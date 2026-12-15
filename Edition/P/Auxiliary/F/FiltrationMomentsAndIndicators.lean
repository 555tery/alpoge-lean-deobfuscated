/- Reading edition
Derives degree and inner product formulas from joint measures, computes indicator
pairings, and expresses bounded filtration pairings as integrals of step pairings.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureMarginals
public import P.Auxiliary.F.FiltrationBoxSumAndComposition

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem jointMeasure_translate_left (x y : Filtration2 L) (c : ℝ) :
    jointMeasure (x.translate2 c) y = (jointMeasure x y).map fun p => (p.1 + c, p.2) :=
  jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step_translate, ← jointMeasure_Ici_prod_Ici]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem measurable_ite_le_fst (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem jointMeasure_indicator_step_left (x y : Filtration2 L) (a : ℝ) :
    jointMeasure (indicator2 (x.step a)) y = (jointMeasure x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  jointMeasure_unique _ _ fun c b => by
    rw [map_measureReal_apply ((measurable_ite_le_fst a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [step_indicator_of_nonpos _ h₀, top_inf_eq, ← jointMeasure_univ_prod_Ici x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [step_indicator_of_pos_le_one _ h₀ h₁, ← jointMeasure_Ici_prod_Ici]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [step_indicator_of_one_lt _ h₁, bot_inf_eq, CompleteValuedLattice.val_bot, ← measureReal_empty (μ := jointMeasure x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem degree_eq_integral_fst (x y : Filtration2 L) : x.mean2 = ∫ p, p.1 ∂jointMeasure x y := by
  rw [mean2, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem degree_eq_integral_snd (x y : Filtration2 L) : y.mean2 = ∫ p, p.2 ∂jointMeasure x y := by
  rw [mean2, ← map_snd_jointMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_fst (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable one_le_two
theorem integrable_snd (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.2) (jointMeasure x y) :=
  (memLp_snd_jointMeasure x y).integrable one_le_two
theorem integrable_fst_mul_snd (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable_mul (memLp_snd_jointMeasure x y)

theorem inner_translate_left (x y : Filtration2 L) (c : ℝ) : pairing2 (x.translate2 c) y = pairing2 x y + c * y.mean2 := by
  rw [inner_eq_integral_mul, inner_eq_integral_mul, jointMeasure_translate_left, integral_map (by fun_prop)
      (by fun_prop), degree_eq_integral_snd x y, ← integral_const_mul,
    ← integral_add (integrable_fst_mul_snd x y) ((integrable_snd x y).const_mul c)]
  simp only [add_mul]

theorem inner_translate_right (x y : Filtration2 L) (c : ℝ) : pairing2 x (y.translate2 c) = pairing2 x y + c * x.mean2 := by
  rw [inner_comm, inner_translate_left, inner_comm]

theorem zero_translate (c : ℝ) : (0 : Filtration2 L).translate2 c = const c := by
  ext a; simp [zero_step, step_const]

theorem inner_const_left (c : ℝ) (y : Filtration2 L) : pairing2 (const c) y = c * y.mean2 := by
  rw [← zero_translate, inner_translate_left, inner_zero_left2, zero_add]

theorem degree_translate (x : Filtration2 L) (c : ℝ) : (x.translate2 c).mean2 = x.mean2 + c * mass2 L := by
  rw [degree_eq_integral_fst _ x, jointMeasure_translate_left, integral_map (by fun_prop) (by fun_prop), degree_eq_integral_fst x x,
    integral_add (integrable_fst x x) (integrable_const c), integral_const, jointMeasure_univ, smul_eq_mul, mul_comm]

theorem first_moment_eq_zero2 : (0 : Filtration2 L).mean2 = 0 := by
  simpa [inner_zero_right2] using (inner_const_left (L := L) 1 0).symm

theorem firstMoment_const (c : ℝ) : (const c : Filtration2 L).mean2 = c * mass2 L := by
  rw [← zero_translate, degree_translate, first_moment_eq_zero2, zero_add]

theorem degree_smul (t : ℝ≥0) (x : Filtration2 L) : (t • x).mean2 = t * x.mean2 := by
  simpa [inner_const_left] using inner_smul_right2 t (const 1) x

theorem inner_indicator_step_eq_integral (x y : Filtration2 L) (a : ℝ) : pairing2 (indicator2 (x.step a)) y =
    ∫ p, (if a ≤ p.1 then p.2 else 0) ∂jointMeasure x y := by
  rw [inner_eq_integral_mul, jointMeasure_indicator_step_left, integral_map
    ((measurable_ite_le_fst a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem step_indicator_one (S : L) : (indicator2 S).step 1 = S := step_indicator_of_pos_le_one S one_pos le_rfl

theorem inner_indicator_steps (x y : Filtration2 L) (a b : ℝ) :
    pairing2 (indicator2 (x.step a)) (indicator2 (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (measurable_ite_le_fst a measurable_const measurable_const)
  have law : jointMeasure y (indicator2 (x.step a)) = (jointMeasure x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [jointMeasure_swap, jointMeasure_indicator_step_left, Measure.map_map measurable_swap
      ((measurable_ite_le_fst a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [inner_comm, inner_indicator_step_eq_integral, law, integral_map hm.aemeasurable
    (measurable_ite_le_fst b measurable_snd measurable_const).aestronglyMeasurable, ← jointMeasure_Ici_prod_Ici,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem inner_indicator_indicator (S T : L) : pairing2 (indicator2 S) (indicator2 T) = val (S ⊓ T) := by
  simpa only [step_indicator_one] using inner_indicator_steps (indicator2 S) (indicator2 T) 1 1

theorem indicator_top : indicator2 (⊤ : L) = const 1 := by
  ext a; simp only [step_indicator, step_const]; split_ifs with h h' <;> first | rfl | linarith

theorem indicator_bot : indicator2 (⊥ : L) = 0 := by
  ext a; simp only [step_indicator, zero_step, ite_self]

theorem degree_indicator (S : L) : (indicator2 S).mean2 = val S := by
  simpa [indicator_top, inner_const_left] using inner_indicator_indicator ⊤ S

theorem norm_indicator_sq (S : L) : norm2 (indicator2 S) ^ 2 = val S := by rw [← inner_self, inner_indicator_indicator, inf_idem]

theorem norm_sq_eq_integral_sq (x : Filtration2 L) : norm2 x ^ 2 = ∫ a, a ^ 2 ∂x.extendedGroupLaw := by
  have diag : jointMeasure x x = x.extendedGroupLaw.map fun a => (a, a) := jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← distribution_Ici]
    congr 1
    ext p
    simp
  rw [← inner_self, inner_eq_integral_mul, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem distribution_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht) (x : Filtration2 L) :
    (map2 f hWitness ht x).extendedGroupLaw = x.extendedGroupLaw :=
  extendedGroupLaw_eq_of_tail _ fun a => by rw [distribution_Ici, step_map, hWitness]

theorem degree_map2 {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht) (x : Filtration2 L) :
    (map2 f hWitness ht x).mean2 = x.mean2 := by rw [mean2, distribution_map, mean2]

theorem dist_map_of_preserves_inf {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht) (hi : ∀ a b,
    f (a ⊓ b) = f a ⊓ f b)
    (x y : Filtration2 L) : dist (map2 f hWitness ht x) (map2 f hWitness ht y) = dist x y := by
  simp only [dist_eq_sqrt_shiftOverlap, shiftOverlap, ValuedLattice.rel, step_map, ← hi, hWitness]

theorem dist_translate_translate (x y : Filtration2 L) (c : ℝ) : dist (x.translate2 c) (y.translate2 c) = dist x y := by
  have shift : ∀ (x y : Filtration2 L) r, shiftOverlap (x.translate2 c) (y.translate2 c) r = shiftOverlap x y r := fun x y r => by
    rw [shiftOverlap, shiftOverlap, ← integral_sub_right_eq_self (fun a => ValuedLattice.rel (x.step a) (y.step (a - r))) c]
    simp only [step_translate, sub_right_comm]
  simp only [dist_eq_sqrt_shiftOverlap, shift]

theorem ae_mem_Icc_of_step_bounds {x : Filtration2 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.extendedGroupLaw, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.extendedGroupLaw, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [distribution_Iio, h₁, mass2, sub_self]
  have high : ∀ᵐ a ∂x.extendedGroupLaw, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.extendedGroupLaw (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [distribution_Ici,
        h₂ _ hq, CompleteValuedLattice.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem norm_sq_le_of_step_bounds {x : Filtration2 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    norm2 x ^ 2 ≤ R ^ 2 * mass2 L := by
  rw [norm_sq_eq_integral_sq, ← distribution_univ x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (memLp_two_id2 x).integrable_sq (integrable_const _) ?_
  filter_upwards [ae_mem_Icc_of_step_bounds h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem integrable_indicator_le_jointMeasure (x y : Filtration2 L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (jointMeasure x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (jointMeasure x y)) :=
    (integrable_snd x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem intervalIntegrable_inner_indicator (x y : Filtration2 L) (a b : ℝ) :
    IntervalIntegrable (fun c => pairing2 (indicator2 (x.step c)) y) volume a b := by
  simp only [inner_indicator_step_eq_integral]
  exact ⟨(integrable_indicator_le_jointMeasure x y a b).integral_prod_left,
      (integrable_indicator_le_jointMeasure x y b a).integral_prod_left⟩

theorem inner_eq_integral_of_step_bounds {x : Filtration2 L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : Filtration2 L) : pairing2 x y = -R * y.mean2 + ∫ a in -R..R, pairing2 (indicator2 (x.step a)) y := by
  have range : ∀ᵐ p ∂jointMeasure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst_jointMeasure]; exact ae_mem_Icc_of_step_bounds h₁ h₂)
  have inner : ∀ᵐ p ∂jointMeasure x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [inner_indicator_step_eq_integral]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (integrable_indicator_le_jointMeasure x y (-R) R),
    integral_congr_ae inner, integral_add (integrable_fst_mul_snd x y) ((integrable_snd x y).const_mul R),
    integral_const_mul, ← degree_eq_integral_snd, ← inner_eq_integral_mul]
  ring

end Filtration2

end AuxiliaryTheory
