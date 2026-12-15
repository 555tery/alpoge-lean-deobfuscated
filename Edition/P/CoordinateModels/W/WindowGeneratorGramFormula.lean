/- Reading edition
Combines controlled digit approximations, interval splitting and Gram monotonicity for
subwindows to identify generator pairings with the smaller level times the logarithmic
overlap measure.
-/

module
public import P.CoordinateModels.W.WindowWeightsAndLogarithmicApproximation
public import P.PrimeCoordinates.T.TailDominanceSlotOrder
import P.CoordinateModels.N.NestedIntervalGeneratorMonotonicity
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts
import all P.PrimeCoordinates.I.IntervalDimensionRowInterpolation

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.GradedWeightFamilies
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def initialDigitWeights (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : WeightedSupportSystem W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : LevelFunction W n := weightedDigitConeSum D n (initialDigitWeights γ j)

theorem initial_digit_weights_admissible {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (j i : ℕ) : isAdmissibleWeight p (initialDigitWeights γ j i) := by
  unfold initialDigitWeights
  split_ifs
  exacts [h, DigitCombination.zero_weight_admissible]

variable {D : WeightedSupportSystem W} [W.IsDense] {E : SampleDomain → ZMod (p ^ n)}

theorem gram_image_translated_image (hp : 7 ≤ p) (hE : Uniform2 E) {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') (hj : j ≤ n) :
    pairing2 (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * logInner p γ γ' := by
  rw [low, low, (weighted_digit_sum_linear_and_gram (initial_digit_weights_admissible h j) (initial_digit_weights_admissible h' j') 1 hE).2.2, D.measure_eq_canonical (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g := fun _ => logInner p γ γ') fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [initialDigitWeights, h₁, h₂, ite_true, logInner]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [initialDigitWeights, h₁.not_gt]

theorem exists_opposite_orthogonal_on (D : WeightedSupportSystem W) (hE : Uniform2 E) :
    ∃ targetFiltration, Filtration2.IsOpposite (prefixPartitionSum W n E) targetFiltration ∧ ∀ y ∈ DigitCombination.digitSumSet D E, Filtration2.CancelsOnSteps (prefixPartitionSum W n E) targetFiltration y := by
  obtain ⟨E', -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨of_equiv2, -, -, eval_pairing_cancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  refine ⟨_, of_equiv2, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact eval_pairing_cancels γ hγ

omit [W.IsDense] in
theorem low_mem2 {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (j : ℕ) : low D n γ j E ∈ DigitCombination.digitSumSet D E :=
  ⟨_, initial_digit_weights_admissible h j, rfl⟩

section One
variable (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l)
include h
theorem controlled_approx_window_low (hj : j ≤ n) (hE : Uniform2 E) : ControlledApprox (prefixPartitionSum W n E) ((L.G j).up n E) (low D n (windowIndicator η l) j E) :=
  ((L.good j).up_properties h hj).2.2.2.2.2 E hE
theorem jet_norm_sq_eq_mul_generic_self (hj : j ≤ n) (hE : Uniform2 E) : norm2 ((L.G j).up n E) ^ 2 = j * dyadicScale η :=
  (L.good j).norm_sq_eq_weighted_step_sum h (RowInterpolation.nondegenerate_reduce hj hE)
theorem gram_generator_nonneg (hj : j ≤ n) (hE : Uniform2 E) {u : W.M.F} (hu : Invariant2 E u) : 0 ≤ pairing2 ((L.G j).up n E) u :=
  gram_nonneg_of_le_self ((L.good j).up_properties h hj).1 ((L.good j).up_properties h hj).2.1 hE (hu.fixed_by_finite_coord_stabilizer hE.1)
theorem level_variance_le_gram_of_le (hj : j ≤ n) (hE : Uniform2 E) {y : LevelFunction W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * dyadicScale η ≤ pairing2 ((L.G j).up n E) (y E) := by
  obtain ⟨symmetric2, -, hGood, -⟩ := (L.good j).up_properties h hj
  have := gram_lower_of_approx_shift (ϱ := 1) symmetric2 (by simpa only [one_smul] using hGood) hE.1 (f := id) hE (hy.perm_apply_eq_of_fixes_torsion hE)
    (approx_le_iff_shift_invariant.1 (app_le_app_iff.1 le) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, jet_norm_sq_eq_mul_generic_self h L hj hE] at this
theorem window_generator_shift (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (DigitCombination.taggedSlot_one_iff_le.2 (L.le_up_of_le h hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    intro E E' hE
    simpa using RowInterpolation.lift_up_shift_add h (L.good j') hj hG' hE
end One

section Two
variable (h : PrimeCoordinates.Orthogonal2 p η l) (h' : PrimeCoordinates.Orthogonal2 p η' l') (L : OrderedLevels D η l) (L' : OrderedLevels D η' l')
include h h'
theorem gram_window_generators_le (hj : j ≤ n) (hj' : j' ≤ n) (hE : Uniform2 E) :
    pairing2 ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * logInner p (windowIndicator η l) (windowIndicator η' l') := by
  obtain ⟨targetFiltration, of_equiv2, eval_pairing_cancels⟩ := exists_opposite_orthogonal_on D hE
  rw [← gram_image_translated_image (D := D) h.hScaledBound8 hE (window_indicator_admissible η l) (window_indicator_admissible η' l') hj]
  exact (gram_le_and_approx_box_of_approx of_equiv2 (eval_pairing_cancels _ (low_mem2 (window_indicator_admissible η l) j)) (eval_pairing_cancels _ (low_mem2 (window_indicator_admissible η' l') j'))
    (controlled_approx_window_low h L hj hE) (controlled_approx_window_low h' L' hj' hE)).1
theorem gram_lower_bound_of_window_subset (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : Uniform2 E) :
    j * dyadicScale η' ≤ pairing2 ((L'.G j).up n E) ((L.G j').up n E) := by
  have symmetric2 := fun i (hi : i ≤ n) => RowInterpolation.symmetric_up2 hi (L'.good i).symmetric2
  have top := (RowInterpolation.symmetric_up2 hj' (L.good j').symmetric2).eqv
  exact level_variance_le_gram_of_le h' L' (hj.trans hj') hE top (Le.trans (symmetric2 j (hj.trans hj')).eqv (symmetric2 j' hj') top
    (L'.le_up_of_le h' hj hj') (RowInterpolation.le_up_of_le hj' (val_add_le h h' sub L L' j')))
end Two

omit [Fact p.Prime] in
theorem lo_pos (h : PrimeCoordinates.Orthogonal2 p η l) : 0 < lo η l := mul_pos (by linarith [h.routing_lower_bound]) (by linarith [h.eta_lt_quarter])
omit [Fact p.Prime] in
theorem lo_lt_hi2 (h : PrimeCoordinates.Orthogonal2 p η l) : lo η l < upperWindow η l := by rw [lo, upperWindow]; nlinarith [h.hEtaNonneg3, h.routing_lower_bound]
omit [Fact p.Prime] in
theorem five_upper_lt_six_lower (h : PrimeCoordinates.Orthogonal2 p η l) : 5 * upperWindow η l < 6 * lo η l := by rw [lo, upperWindow]; nlinarith [h.eta_lt_quarter, h.routing_lower_bound]
omit [Fact p.Prime] in
theorem variance_eq_log_upper_sub_log_lower (h : PrimeCoordinates.Orthogonal2 p η l) : dyadicScale η = Real.log (upperWindow η l) - Real.log (lo η l) := by
  have hlNe : l ≠ 0 := ne_of_gt (by linarith [h.routing_lower_bound])
  rw [← Real.log_div ((lo_pos h).trans (lo_lt_hi2 h)).ne' (lo_pos h).ne', lo, upperWindow, mul_div_mul_left _ _ hlNe, dyadicScale]

omit [Fact p.Prime] in
theorem window_indicator_mul_eq_intersection (η l η' l' μ : ℝ) : (windowIndicator η l μ * windowIndicator η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (upperWindow η l) (upperWindow η' l'))).indicator 1 μ := by
  rw [← Set.Ioo_inter_Ioo, Set.inter_indicator_one]
  by_cases a : μ ∈ joinShiftedUnit η l <;> by_cases b : μ ∈ joinShiftedUnit η' l' <;> simp [windowIndicator, a, b, ← joinShiftedUnit.eq_1]
theorem window_pairing_eq_zero_of_disjoint (h : min (upperWindow η l) (upperWindow η' l') ≤ max (lo η l) (lo η' l')) :
    logInner p (windowIndicator η l) (windowIndicator η' l') = 0 := by
  simp [logInner, window_indicator_mul_eq_intersection, Set.Ioo_eq_empty h.not_gt]
theorem window_pairing_eq_overlap_variance (h : PrimeCoordinates.Orthogonal2 p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : upperWindow η'' l'' = min (upperWindow η l) (upperWindow η' l')) : logInner p (windowIndicator η l) (windowIndicator η' l') = dyadicScale η'' := by
  rw [← h.window_indicator_moments.1, logInner]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [window_indicator_mul_eq_intersection, ← a, ← b]
  by_cases c : μ ∈ joinShiftedUnit η'' l'' <;> simp [windowIndicator, c, ← joinShiftedUnit.eq_1]

theorem window_generator_eq_box_of_split (h : PrimeCoordinates.Orthogonal2 p η l) (h' : PrimeCoordinates.Orthogonal2 p η' l') (h'' : PrimeCoordinates.Orthogonal2 p η'' l'') (L : OrderedLevels D η l)
    (L' : OrderedLevels D η' l') (L'' : OrderedLevels D η'' l'') (a : lo η' l' = lo η l) (b : upperWindow η' l' = lo η'' l'')
    (c : upperWindow η'' l'' = upperWindow η l) (hj : j ≤ n) (hE : Uniform2 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have sub' : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l := Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (lo_lt_hi2 h'').le)
  have hIooSubset : joinShiftedUnit η'' l'' ⊆ joinShiftedUnit η l := Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (lo_lt_hi2 h').le) c.le
  have h₁ := gram_lower_bound_of_window_subset h h' L L' sub' le_rfl hj hE
  have h₂ := gram_lower_bound_of_window_subset h h'' L L'' hIooSubset le_rfl hj hE
  have h₃ := gram_window_generators_le h' h'' L' L'' hj hj hE
  rw [window_pairing_eq_zero_of_disjoint ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))), mul_zero] at h₃
  have h₄ := inner_box_left_of_compatible ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add : dyadicScale η = dyadicScale η' + dyadicScale η'' := by rw [variance_eq_log_upper_sub_log_lower h, variance_eq_log_upper_sub_log_lower h', variance_eq_log_upper_sub_log_lower h'', a, b, c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, jet_norm_sq_eq_mul_generic_self h L hj hE, jet_norm_sq_eq_mul_generic_self h' L' hj hE, jet_norm_sq_eq_mul_generic_self h'' L'' hj hE, add]
  rw [inner_comm] at h₁ h₂
  linarith

variable (D) in
theorem exists_family_for_subinterval (h : PrimeCoordinates.Orthogonal2 p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) {a b : ℝ} (ha : lo η l ≤ a) (hab : a < b)
    (hb : b ≤ upperWindow η l) : ∃ η' l', PrimeCoordinates.Orthogonal2 p η' l' ∧ lo η' l' = a ∧ upperWindow η' l' = b ∧ Nonempty (OrderedLevels D η' l') := by
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (lo_lt_hi2 h)).1 hI
  obtain ⟨η', l', h', e₁, e₂⟩ := exists_orthogonal_window h.hScaledBound8 (h₁.trans ha) hab (hb.trans h₂) (by linarith [five_upper_lt_six_lower h])
  exact ⟨η', l', h', e₁, e₂, exists_lp_isometry_of_opposite_pairs h'⟩

def ImportedBelow (L' : OrderedLevels D η' l') (L : OrderedLevels D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : SampleDomain → ZMod (p ^ n)⦄, Uniform2 E → ∀ ⦃u : W.M.F⦄, Invariant2 E u →
    pairing2 u ((L'.G j).up n E) ≤ pairing2 u ((L.G j).up n E)

theorem split_families_below (h : PrimeCoordinates.Orthogonal2 p η l) (h' : PrimeCoordinates.Orthogonal2 p η' l') (h'' : PrimeCoordinates.Orthogonal2 p η'' l'') (L : OrderedLevels D η l)
    (L' : OrderedLevels D η' l') (L'' : OrderedLevels D η'' l'') (a : lo η' l' = lo η l) (b : upperWindow η' l' = lo η'' l'')
    (c : upperWindow η'' l'' = upperWindow η l) : ImportedBelow L' L ∧ ImportedBelow L'' L := by
  constructor <;> intro n j hj E hE u hu <;> rw [window_generator_eq_box_of_split h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
  · exact le_add_of_nonneg_right (inner_comm u _ ▸ gram_generator_nonneg h'' L'' hj hE hu)
  · exact le_add_of_nonneg_left (inner_comm u _ ▸ gram_generator_nonneg h' L' hj hE hu)

theorem exists_limit_of_antitone2 (h : PrimeCoordinates.Orthogonal2 p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) (L : OrderedLevels D η l) {a : ℝ} (ha : lo η l ≤ a)
    (hb : a < upperWindow η l) :
    ∃ η' l', PrimeCoordinates.Orthogonal2 p η' l' ∧ lo η' l' = a ∧ upperWindow η' l' = upperWindow η l ∧ ∃ L' : OrderedLevels D η' l', ImportedBelow L' L := by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η, l, h, e, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := exists_family_for_subinterval D h hI le_rfl lt hb.le
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := exists_family_for_subinterval D h hI ha hb le_rfl
    exact ⟨η₂, l₂, h₂, a₂, b₂, L₂, (split_families_below h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
theorem exists_left_subwindow_below (h : PrimeCoordinates.Orthogonal2 p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) (L : OrderedLevels D η l) {b : ℝ} (ha : lo η l < b)
    (hb : b ≤ upperWindow η l) :
    ∃ η' l', PrimeCoordinates.Orthogonal2 p η' l' ∧ lo η' l' = lo η l ∧ upperWindow η' l' = b ∧ ∃ L' : OrderedLevels D η' l', ImportedBelow L' L := by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η, l, h, rfl, e.symm, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := exists_family_for_subinterval D h hI le_rfl ha hb
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := exists_family_for_subinterval D h hI ha.le lt le_rfl
    exact ⟨η₁, l₁, h₁, a₁, b₁, L₁, (split_families_below h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩

theorem overlap_mul_level_le_gram (h : PrimeCoordinates.Orthogonal2 p η l) (h' : PrimeCoordinates.Orthogonal2 p η' l') (hI : joinShiftedUnit η l ⊆ admissibleWindow p) (L : OrderedLevels D η l)
    (L' : OrderedLevels D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : Uniform2 E) :
    j * logInner p (windowIndicator η l) (windowIndicator η' l') ≤ pairing2 ((L.G j).up n E) ((L'.G j').up n E) := by
  have fix := (RowInterpolation.symmetric_up2 hj' (L'.good j').symmetric2).eqv.perm_apply_eq_of_fixes_torsion hE
  rcases le_or_gt (min (upperWindow η l) (upperWindow η' l')) (max (lo η l) (lo η' l')) with linear_relation_descent | lt
  · rw [window_pairing_eq_zero_of_disjoint linear_relation_descent, mul_zero]
    exact gram_generator_nonneg h L (hj.trans hj') hE fix
  obtain ⟨η₁, l₁, h₁, a₁, b₁, L₁, hFirstStep2⟩ := exists_limit_of_antitone2 h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁ : joinShiftedUnit η₁ l₁ ⊆ admissibleWindow p := (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂, l₂, h₂, a₂, b₂, L₂, hSecondStep⟩ := exists_left_subwindow_below h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub : joinShiftedUnit η₂ l₂ ⊆ joinShiftedUnit η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂, a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [window_pairing_eq_overlap_variance h₂ (a₂.trans a₁) b₂, inner_comm]
  exact ((gram_lower_bound_of_window_subset h' h₂ L' L₂ sub hj hj' hE).trans_eq (inner_comm _ _)).trans
    ((hSecondStep (hj.trans hj') hE fix).trans (hFirstStep2 (hj.trans hj') hE fix))

omit [W.IsDense] in
theorem weightPairing_comm (γ γ' : ℝ → ℝ≥0) : logInner p γ γ' = logInner p γ' γ := by simp only [logInner, mul_comm]

theorem gram_generators_eq (h : PrimeCoordinates.Orthogonal2 p η l) (h' : PrimeCoordinates.Orthogonal2 p η' l') (hI : joinShiftedUnit η l ⊆ admissibleWindow p) (hI' : joinShiftedUnit η' l' ⊆ admissibleWindow p)
    (L : OrderedLevels D η l) (L' : OrderedLevels D η' l') (hj : j ≤ n) (hj' : j' ≤ n) (hE : Uniform2 E) :
    pairing2 ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * logInner p (windowIndicator η l) (windowIndicator η' l') := by
  refine le_antisymm (gram_window_generators_le h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact overlap_mul_level_le_gram h h' hI L L' le hj' hE
  · rw [min_eq_right le, weightPairing_comm, inner_comm]
    exact overlap_mul_level_le_gram h' h hI' L' L le hj hE

end AuxiliaryTheory.CoordinateModels.GradedWeightFamilies
