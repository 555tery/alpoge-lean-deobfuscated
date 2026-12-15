/- Reading edition
Shows that valuation-preserving order maps increase Gram pairings and preserve norms,
characterizes equality through joint measures, and bounds distances for maps with
controlled valuation increments.
-/

module

public import P.Filtrations.I.IndicatorGramVariationalBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

section MonotoneMap
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include hWitness in
private theorem val_inf_le_map (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (hWitness _).ge.trans (val_mono (f.mono.map_inf_le S T))

include hWitness in
private theorem step_term_le_map (S : L) (y : Filtration2 L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [hWitness S]
  exact sub_le_sub_right (val_inf_le_map f hWitness _ _) _

private theorem gram_boolIndicator_le_map (S : L) (y : Filtration2 L) : pairing2 (indicator2 S) y ≤ pairing2
    (indicator2 (f S)) (map2 f hWitness ht y) := by
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral]
  exact integral_mono (integrable_centered_val_inf_step _ _) (integrable_centered_val_inf_step _ _) (step_term_le_map f hWitness S y)

private theorem centered_step_gram_le_map (x y : Filtration2 L) (a : ℝ) : pairing2 (indicator2 (x.step a)) y -
    (if a ≤ 0 then y.mean2 else 0) ≤
    pairing2 (indicator2 (f (x.step a))) (map2 f hWitness ht y) - if a ≤ 0 then (map2 f hWitness ht y).mean2 else 0 := by
  rw [degree_map2]
  exact sub_le_sub_right (gram_boolIndicator_le_map f hWitness ht _ y) _

theorem inner_le_map_and_norm_map (x y : Filtration2 L) :
    pairing2 x y ≤ pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) ∧ norm2 (map2 f hWitness ht x) = norm2 x := by
  refine ⟨?_, (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by rw [norm_sq_eq_integral_sq, norm_sq_eq_integral_sq,
      distribution_map])⟩
  rw [inner_eq_integral_centered_step, inner_eq_integral_centered_step]
  exact integral_mono (integrable_centered_inner_step _ _) (integrable_centered_inner_step _ _)
      (centered_step_gram_le_map f hWitness ht x y)

private theorem val_inf_step_eq_of_map_gram_le {S : L} {y : Filtration2 L} (h : pairing2 (indicator2 (f S))
    (map2 f hWitness ht y) ≤ pairing2 (indicator2 S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral] at h
  have ae := ae_eq_of_ae_le_integral_ge (integrable_centered_val_inf_step S y) (integrable_centered_val_inf_step (f S)
      (map2 f hWitness ht y))
    (.of_forall (step_term_le_map f hWitness S y)) h
  refine eq_of_ae_eq_of_tendsto_left (ae.mono fun c hc => ?_) (tendsto_val_inf_step_left S y b)
    (tendsto_val_inf_step_left (f S) (map2 f hWitness ht y) b)
  simpa only [hWitness S, sub_left_inj] using hc

theorem joint_measure_map_of_inner_le {x y : Filtration2 L} (h : pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) ≤ pairing2 x y) :
    jointMeasure (map2 f hWitness ht x) (map2 f hWitness ht y) = jointMeasure x y := by
  rw [inner_eq_integral_centered_step, inner_eq_integral_centered_step] at h
  have ae := ae_eq_of_ae_le_integral_ge (integrable_centered_inner_step x y) (integrable_centered_inner_step
      (map2 f hWitness ht x) (map2 f hWitness ht y))
    (.of_forall (centered_step_gram_le_map f hWitness ht x y)) h
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [jointMeasure_Ici_prod_Ici]
  refine val_inf_step_eq_of_map_gram_le f hWitness ht (eq_of_ae_eq_of_tendsto_left (ae.mono fun c hc =>
      ?_) (tendsto_gram_indicator_step_left x y a)
    (tendsto_gram_indicator_step_left (map2 f hWitness ht x) (map2 f hWitness ht y) a)).ge b
  simpa only [degree_map2, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hWitness hi in
private theorem le_of_map_le_map {a b : L} (h : f a ≤ f b) : a ≤ b :=
  ValuedLattice.le_of_rel_nonpos (by rw [ValuedLattice.rel, ← hWitness, ← hWitness (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem range_map_eq : range (map2 f hWitness ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (le_of_map_le_map f hWitness hi e.le).antisymm (le_of_map_le_map f hWitness hi e.ge)
  have anti : Antitone s := fun a b hab => le_of_map_le_map f hWitness hi (by rw [hs, hs]; exact y.anti hab)
  have hValDiffLe : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [hWitness, hWitness, one_mul]
  have hValStepEq : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, hWitness]
  have hMassEq : mass2 L = mass2 L' := by rw [mass2, mass2, ← hWitness, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, Filtration2.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CompleteValuedLattice.map_iInf_directed f.mono hValDiffLe dir]
    simp only [hs]
  · rw [CompleteValuedLattice.map_iSup_directed f.mono hValDiffLe anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [CompleteValuedLattice.map_iInf_directed f.mono hValDiffLe anti.directed_ge, map_bot_of_val_eq f hWitness]
    simpa only [hs] using y.bot
  · simpa only [hValStepEq] using y.lowerIntegrable
  · simpa only [hValStepEq, hMassEq] using y.upperIntegrable
end MonotoneMap

section OrderMap
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
  (hWitness : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem shiftOverlap_mapBounded_le (x y : Filtration2 L) {r : ℝ} (hr : 0 ≤ r) :
    shiftOverlap (mapBounded f C hWitness ht hb x) (mapBounded f C hWitness ht hb y) r ≤ C * shiftOverlap x y r := by
  rw [shiftOverlap, shiftOverlap, ← integral_const_mul]
  refine integral_mono (integrable_rel _ _ r hr) ((integrable_rel x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (val_mono (f.mono.map_inf_le _ _)) _).trans (hWitness _ _ inf_le_left)

theorem dist_map_bounded_le (x y : Filtration2 L) : dist (mapBounded f C hWitness ht hb x)
    (mapBounded f C hWitness ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (shiftOverlap x y r + shiftOverlap y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _) (integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _))
  rw [dist_eq_sqrt_shiftOverlap, dist_eq_sqrt_shiftOverlap, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrableOn_pair _ _).add (integrableOn_pair _ _))
    (((integrableOn_pair x y).add (integrableOn_pair y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (shiftOverlap_mapBounded_le f C hWitness ht hb x y (le_of_lt hr))
      (shiftOverlap_mapBounded_le f C hWitness ht hb y x (le_of_lt hr))

end OrderMap

end AuxiliaryTheory.Filtration2.FiltrationGeometry
