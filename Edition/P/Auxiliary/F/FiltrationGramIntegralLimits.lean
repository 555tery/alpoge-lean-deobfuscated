/- Reading edition
Establishes measurability and integrability of functions composed with filtration steps,
an integral bound, and shows Gram pairings of filtrations are preserved in the limit under
value-preserving monotone maps.
-/

module

public import P.Auxiliary.F.FiltrationInnerProductLayerCake

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_comp_of_finite_range {β : Type*} [MeasurableSpace β] (χ : α → β) : Measurable fun a => χ (s a) :=
  fun t _ => by
    have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet

theorem integrable_comp_of_eventually_const {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have hMeasurableDiff : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (measurable_comp_of_finite_range anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne hMeasurableDiff.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain

namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem integratedDegree_eq_integral_of_int {deg : L → ℝ} {x : Filtration2 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integratedDegree]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem SupportedIn.integrable_and_integral_le_of_nonneg {x : Filtration2 L} {R : ℝ} (hR : SupportedIn x R)
    (hRNonneg : 0 ≤ R) (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (integrable_step_of_finite_range hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring

theorem tendsto_scaled_step_integral {ι : Type*} {l : Filter ι} {x : Filtration2 L} (hx : (range x.step).Finite) (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_range hx
  have bound : Tendsto (fun i => 2 * (R : ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2 * (R : ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.integrable_and_integral_le_of_nonneg R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))

section MonotoneMap
variable {L' : Type*} [CompleteValuedLattice L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L') (hWitness : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_gram_indicator_map_sub (S : L) {y : Filtration2 L} (hy : (range y.step).Finite) :
    Tendsto (fun i => pairing2 (indicator2 (f i S)) (map2 (f i) (hWitness i) (ht i) y) - pairing2 (indicator2 S) y) l (𝓝 0) := by
  refine (tendsto_scaled_step_integral hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [map_bot_of_val_eq (f i) (hWitness i), CompleteValuedLattice.val_bot]
  · simp [ht, hWitness]
  · rw [inner_indicator_eq_integral, inner_indicator_eq_integral, ← integral_sub (integrable_centered_val_inf_step _ _)
      (integrable_centered_val_inf_step _ _)]
    simp only [step_map, hWitness, sub_sub_sub_cancel_right]

private theorem tendsto_gram_map_sub {x y : Filtration2 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    Tendsto (fun i => pairing2 (map2 (f i) (hWitness i) (ht i) x) (map2 (f i) (hWitness i) (ht i) y) - pairing2 x y) l (𝓝 0) := by
  refine (tendsto_scaled_step_integral hx (fun i S => pairing2 (indicator2 (f i S)) (map2 (f i) (hWitness i)
      (ht i) y) - pairing2 (indicator2 S) y)
    (fun i => ?_) (fun i => ?_) fun S => tendsto_gram_indicator_map_sub f hWitness ht lim S hy).congr fun i => ?_
  · simp [map_bot_of_val_eq (f i) (hWitness i), indicator_bot]
  · simp [ht, inner_indicator_top, degree_map2]
  · rw [inner_eq_integral_centered_step, inner_eq_integral_centered_step,
      ← integral_sub (integrable_centered_inner_step _ _) (integrable_centered_inner_step _ _)]
    simp only [step_map, degree_map2, sub_sub_sub_cancel_right]

theorem tendsto_gram_map (x y : Filtration2 L) :
    Tendsto (fun i => pairing2 (map2 (f i) (hWitness i) (ht i) x) (map2 (f i) (hWitness i) (ht i) y)) l (𝓝 (pairing2 x y)) := by
  have hNormPreserved : ∀ i z, norm2 (map2 (f i) (hWitness i) (ht i) z) = norm2 z := fun i z => (inner_le_map_and_norm_map _ _ _ z z).2
  have short : ∀ i z z', dist (map2 (f i) (hWitness i) (ht i) z) (map2 (f i) (hWitness i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (lipschitz_map (f i) (hWitness i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, hxApprox⟩ := exists_finite_approx x (ε := ε / 5 / (norm2 y + 1)) (by have := normOf_nonneg y; positivity)
  obtain ⟨y', -, hy', -, hyApprox⟩ := exists_finite_approx y (ε := ε / 5 / (norm2 x' + 1)) (by have := normOf_nonneg x'; positivity)
  rw [lt_div_iff₀ (by have := normOf_nonneg y; positivity)] at hxApprox
  rw [lt_div_iff₀ (by have := normOf_nonneg x'; positivity)] at hyApprox
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_gram_map_sub f hWitness ht lim hx' hy') (ε / 5) (by positivity)]
    with i hi
  have h₁ := abs_inner_sub_le_norm_mul_dist y x x'
  have h₂ := abs_inner_sub_le_norm_mul_dist x' y y'
  have h₃ := (abs_inner_sub_le_norm_mul_dist (map2 (f i) (hWitness i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (normOf_nonneg _))
  have h₄ := (abs_inner_sub_le_norm_mul_dist (map2 (f i) (hWitness i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (normOf_nonneg _))
  rw [hNormPreserved] at h₃ h₄
  rw [inner_comm y, inner_comm y] at h₁
  rw [inner_comm (map2 (f i) (hWitness i) (ht i) y), inner_comm (map2 (f i) (hWitness i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end MonotoneMap

end Filtration2
end AuxiliaryTheory
