/- Reading edition
Studies splitting for opposite filtrations, bounds filtration distances using step
discrepancies and truncation errors, and derives inner product preservation for
filtrations sharing steps.
-/

module

public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
public import P.Auxiliary.F.FiltrationApproximationAndMerging
public import P.Auxiliary.F.FiltrationFirstMomentIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L] {x x' n n' y : Filtration2 L} {S T : L}

theorem IsOpposite.compatible_pairs_swap (hx : IsOpposite x x') (hn : IsOpposite n n') (h : CancelsOnSteps n n' x)
    (h' : CancelsOnSteps n n' x') :
    CancelsOnSteps x x' n ∧ CancelsOnSteps x x' n' := by
  rw [hn.compatible_iff_inner_add_eq_zero, inner_comm x, inner_comm x] at h
  rw [hn.compatible_iff_inner_add_eq_zero, inner_comm x', inner_comm x'] at h'
  rw [hx.compatible_iff_inner_add_eq_zero, hx.compatible_iff_inner_add_eq_zero]
  constructor <;> linarith [hx.inner_add_inner_nonpos n, hx.inner_add_inner_nonpos n']

theorem IsOpposite.isCellSplit_sup_inf (h : IsOpposite x x') (hS : IsCellSplit x x' S) (hT : IsCellSplit x x' T) :
    IsCellSplit x x' (S ⊔ T) ∧ IsCellSplit x x' (S ⊓ T) := by
  unfold IsCellSplit at *
  constructor <;> linarith [h.inner_add_inner_nonpos (indicator2 (S ⊔ T)), h.inner_add_inner_nonpos (indicator2 (S ⊓ T)),
      inner_indicator_supermodular x S T,
    inner_indicator_supermodular x' S T]

theorem isCellSplit_bot (x x' : Filtration2 L) : IsCellSplit x x' ⊥ := by simp [IsCellSplit, indicator_bot]

theorem IsOpposite.degree_add_eq_zero (h : IsOpposite x x') : x.mean2 + x'.mean2 = 0 := by rw [← degree_box, h, first_moment_eq_zero2]

theorem IsOpposite.isCellSplit_top (h : IsOpposite x x') : IsCellSplit x x' ⊤ := by
  simpa [IsCellSplit, indicator_top, inner_const_left] using h.degree_add_eq_zero

theorem IsOpposite.isCellSplit_finset_sup (h : IsOpposite x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, IsCellSplit x x' (A j)) : IsCellSplit x x' (s.sup A) :=
  Finset.sup_induction (isCellSplit_bot x x') (fun _ a _ b => (h.isCellSplit_sup_inf a b).1) hA

theorem IsCellSplit.smul (h : IsCellSplit x x' S) (c : ℝ≥0) : IsCellSplit (c • x) (c • x') S := by
  rw [IsCellSplit, inner_smul_right2, inner_smul_right2, ← mul_add, h, mul_zero]

theorem IsOpposite.eq_of_compatible_opposite (h : IsOpposite x x') (h' : IsOpposite x y) (hy : CancelsOnSteps x x' y) : y = x' :=
  h.field_point_ext_of_base_change hy h.compatible_right (Eq.trans h'.symm (Eq.symm h.symm))

theorem IsOpposite.step_inf (h : IsOpposite x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := inf_step_le_box_step_add x x' a b
  rwa [h, zero_eq_mk2, step_const_of_lt hab, le_bot_iff] at this

theorem opposite_of_disjoint_steps (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.mean2 + x'.mean2) : IsOpposite x x' := by
  refine box_eq_of_step_and_firstMoment_le (fun a b => ?_) (by rwa [first_moment_eq_zero2])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [zero_eq_mk2, step_const_of_le hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem IsOpposite.translate2 (h : IsOpposite x x') (c : ℝ) : IsOpposite (x.translate2 c) (x'.translate2 (-c)) :=
  opposite_of_disjoint_steps (fun a b hab => h.step_inf (by linarith))
    (by rw [degree_translate, degree_translate]; linarith [h.degree_add_eq_zero])

theorem IsOpposite.dist_eq2 (hx : IsOpposite x x') (hn : IsOpposite n n') (h : CancelsOnSteps n n' x') (h' : CancelsOnSteps x x' n) :
    dist x' n' = dist x n := by
  rw [hn.compatible_iff_inner_add_eq_zero] at h
  rw [hx.compatible_iff_inner_add_eq_zero, inner_comm n, inner_comm n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner,
      (norm_inner_dist_of_box_eq_zero hx).1, (norm_inner_dist_of_box_eq_zero hn).1]
  linarith

theorem truncate_smul {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : Filtration2 L) : (c • x).truncate2 (c * A) = c • x.truncate2 A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [step_truncate, smul_step_of_ne_zero hc, smul_step_of_ne_zero hc, step_truncate]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem dist_le_of_bounded_step_dist {R η : ℝ} (hR : 0 ≤ R) (hx : SupportedIn x R) (hy : SupportedIn y R)
    (h : ∀ a, dist2 (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (valDist_nonneg _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointMeasure x y) := (integrable_fst x y).sub (integrable_snd x y)
  have hSubIntegrable : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (jointMeasure x y) := (integrable_snd x y).sub (integrable_fst x y)
  have swap : ∫ p, max (p.2 - p.1) 0 ∂jointMeasure x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← integral_pos_sub_eq_integral_rel, jointMeasure_swap x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂jointMeasure x y = ∫ a, dist2 (x.step a) (y.step a) := by
    simp only [valDist_eq_rel_add_rel]
    rw [integral_add (integrable_rel_step x y) (integrable_rel_step y x), ← swap, ← integral_pos_sub_eq_integral_rel,
      ← integral_add int.pos_part hSubIntegrable.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, dist2 (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => valDist_nonneg _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), valDist_self]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), valDist_self]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((dist_sq_and_norm_sq_sub_le hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem dist_le_truncation_errors {η : ℝ} (h : ∀ a, dist2 (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.truncate2 A) + dist y (y.truncate2 A) + 2 * A * √η := by
  have hTruncateDist : dist (x.truncate2 A) (y.truncate2 A) ≤ 2 * A * √η :=
    dist_le_of_bounded_step_dist A.2 (truncate_supportedIn x A) (truncate_supportedIn y A) fun a => by
      rw [step_truncate, step_truncate]
      split_ifs
      exacts [(valDist_self _).trans_le ((valDist_nonneg _ _).trans (h a)), h a,
        (valDist_self _).trans_le ((valDist_nonneg _ _).trans (h a))]
  linarith [dist_triangle4 x (x.truncate2 A) (y.truncate2 A) y, dist_comm y (y.truncate2 A)]

theorem dist_truncate_eq_of_measure_eq {L' : Type*} [CompleteValuedLattice L'] {y : Filtration2 L'} (h :
    x.extendedGroupLaw = y.extendedGroupLaw) (A : ℝ≥0) :
    dist x (x.truncate2 A) = dist y (y.truncate2 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_truncate_sq, dist_truncate_sq, h]

section Map
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem inner_map_step_eq {V : Filtration2 L} (h : pairing2 (map2 f hWitness ht V) (map2 f hWitness ht y) ≤ pairing2 V y) (a : ℝ) :
    pairing2 (indicator2 (f (V.step a))) (map2 f hWitness ht y) = pairing2 (indicator2 (V.step a)) y := by
  rw [← step_map f hWitness ht, inner_indicator_step_eq_integral, inner_indicator_step_eq_integral,
      joint_measure_map_of_inner_le f hWitness ht h]

theorem inner_map_eq_of_steps_subset {V : Filtration2 L} (h : pairing2 (map2 f hWitness ht V) (map2 f hWitness ht y) ≤ pairing2 V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) = pairing2 x y := by
  rw [inner_eq_integral_centered_step, inner_eq_integral_centered_step x y, degree_map2]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [step_map, e]
  · rw [ht, indicator_top, indicator_top, inner_const_left, inner_const_left, degree_map2]
  · rw [map_bot_of_val_eq f hWitness, indicator_bot, indicator_bot, inner_zero_left2, inner_zero_left2]
  · exact inner_map_step_eq f hWitness ht h b
end Map

end Filtration2
end AuxiliaryTheory
