/- Reading edition
Defines weights supported in the window (2, p/2), logarithmic inner products and
distances, and shows such weights are approximated by combinations of orthogonal window
indicators with explicit moment computations.
-/

module
public import P.PrimeCoordinates.T.TowerGeneratorCone
import P.CoordinateModels.S.SeparatedWindowApproximation
import P.PrimeCoordinates.S.SimpleApproximationOfBoundedProfiles

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates ProjectionDecomposition

def admissibleWindow (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def isWindowWeight (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := isAdmissibleWeight p γ ∧ ∀ μ ∉ admissibleWindow p, γ μ = 0
def indicatorWeight (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def windowOne (p : ℕ) : ℝ → ℝ≥0 := (admissibleWindow p).indicator 1
def logInner (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p
def logIntegral (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂logMeasure p
def logDistSq (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}

theorem isWindowWeight.topPath : isWindowWeight p 0 := ⟨DigitCombination.zero_weight_admissible, fun _ _ => rfl⟩
theorem isWindowWeight.add (h : isWindowWeight p γ) (h' : isWindowWeight p γ') : isWindowWeight p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by rw [Pi.add_apply, h.2 μ hμ, h'.2 μ hμ, add_zero]⟩
theorem isWindowWeight.smul (h : isWindowWeight p γ) (c : ℝ≥0) : isWindowWeight p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by rw [Pi.smul_apply, h.2 μ hμ, smul_zero]⟩
theorem isWindowWeight.sub2 (h : isWindowWeight p γ) (h' : Measurable γ') : isWindowWeight p (γ - γ') :=
  ⟨h.1.sub2 h', fun μ hμ => by rw [Pi.sub_apply, h.2 μ hμ, zero_tsub]⟩
theorem isWindowWeight.sum2 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, isWindowWeight p (f i)) :
    isWindowWeight p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => isWindowWeight.add) isWindowWeight.topPath h
private theorem isWindowWeight_indicator (h : isAdmissibleWeight p γ) (hU : MeasurableSet U) (hU' :
    U ⊆ admissibleWindow p) : isWindowWeight p (U.indicator γ) :=
  ⟨h.indicator3 hU, fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
theorem isWindowWeight_windowOne : isWindowWeight p (windowOne p) :=
    isWindowWeight_indicator DigitCombination.is_admissible_weight_one measurableSet_Ioo le_rfl
theorem isWindowWeight_windowIndicator (h : joinShiftedUnit η l ⊆ admissibleWindow p) : isWindowWeight p
    (windowIndicator η l) := isWindowWeight_indicator DigitCombination.is_admissible_weight_one measurableSet_Ioo h
theorem isWindowWeight_identityIndicator (hU : MeasurableSet U) (h : U ⊆ admissibleWindow p) :
    isWindowWeight p (indicatorWeight U) := isWindowWeight_indicator isAdmissibleWeight.id2 hU h
theorem logDistSq_eq (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') : logDistSq p γ γ' =
    logInner p γ γ + logInner p γ' γ' - 2 * logInner p γ γ' :=
  h.integral_sub_sq_eq logMeasure_compl_Ico_eq_zero h'
theorem logInner_add_right (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') {δ : ℝ → ℝ≥0} (hδ : isAdmissibleWeight p δ) :
    logInner p δ (γ + γ') = logInner p δ γ + logInner p δ γ' := by
  refine .trans ?_ (integral_add ((hδ.mul h).integrable2 logMeasure_compl_Ico_eq_zero)
      ((hδ.mul h').integrable2 logMeasure_compl_Ico_eq_zero))
  simp only [logInner, Pi.add_apply, NNReal.coe_add, mul_add]

omit [Fact p.Prime] in
private theorem integrable_sq_diff (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (logMeasure p) :=
  ((h.profile_mem_lp_two logMeasure_compl_Ico_eq_zero).sub (h'.profile_mem_lp_two logMeasure_compl_Ico_eq_zero)).integrable_sq
private theorem logDistSq_triangle (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') {δ : ℝ →
    ℝ≥0} (hδ : isAdmissibleWeight p δ) :
    logDistSq p γ γ' ≤ 2 * logDistSq p γ δ + 2 * logDistSq p δ γ' := by
  have i₁ := (integrable_sq_diff h hδ).const_mul 2
  have i₂ := (integrable_sq_diff hδ h').const_mul 2
  rw [logDistSq, logDistSq, logDistSq, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (integrable_sq_diff h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]

set_option linter.unusedSectionVars false in
theorem exists_orthogonal_window (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2) (short : 5 * b < 6 * a) :
    ∃ η l, PrimeCoordinates.Orthogonal2 p η l ∧ lo η l = a ∧ upperWindow η l = b := by
  have pos : 0 < 2 * a + b := by linarith
  have hLoEq : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by
    rw [lo]
    field_simp
    ring
  have hHiEq : upperWindow (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by
    rw [upperWindow]
    field_simp
    ring
  refine ⟨_, _, window_parameters_of_bounds hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨hLoEq.symm ▸ ha,
      hHiEq.symm ▸ hb⟩, hLoEq, hHiEq⟩
  rw [div_lt_iff₀ pos]
  linarith

private theorem exists_continuous_approx (h : isWindowWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ isAdmissibleWeight p g ∧ logDistSq p γ ((admissibleWindow p).indicator g) ≤ ε := by
  have two : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨f, close, mem⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.profile_mem_lp_two (logMeasure_compl_Ico_eq_zero (p := p))) hε
  have cont : Continuous fun μ => (f μ).toNNReal := continuous_real_toNNReal.comp f.continuous
  have weight3 : isAdmissibleWeight p fun μ => (f μ).toNNReal := ⟨cont.measurable, ‖f‖.toNNReal, by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_, cont, weight3, le_trans ?_ close⟩
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine integral_mono (integrable_sq_diff h.1 (weight3.indicator3 measurableSet_Ioo))
    ((h.1.profile_mem_lp_two logMeasure_compl_Ico_eq_zero).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ : μ ∈ admissibleWindow p
  · simp only [Set.indicator_of_mem hμ, Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ, h.2 μ hμ, sub_self]
    simpa using sq_nonneg (f μ)

theorem exists_window_combination_approx (hp : 7 ≤ p) (h : isWindowWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0), (∀ i, PrimeCoordinates.Orthogonal2 p (η i) (l i) ∧
        joinShiftedUnit (η i) (l i) ⊆ admissibleWindow p) ∧
      logDistSq p γ (∑ i, c i • windowIndicator (η i) (l i)) < ε := by
  obtain ⟨g, cont, weight3, close⟩ := exists_continuous_approx h (ε := ε / 4) (by linarith)
  obtain ⟨η, Λ, -, hClose, sub, close'⟩ :=
    exists_cellDecomposition (U := admissibleWindow p) hp isOpen_Ioo le_rfl cont weight3 (ε := ε / 4) (by linarith)
  refine ⟨Λ.card, fun _ => η, fun i => Λ.equivFin.symm i, fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨hClose.par _ (Λ.equivFin.symm i).2, sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l : Λ => g (lo η l) • windowIndicator η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • windowIndicator η l]
  have := logDistSq_triangle h.1 (DigitCombination.admissible_sum (s := Λ) fun l _ => (window_indicator_admissible η l).smul (g (lo η l)))
    (weight3.indicator3 (I := admissibleWindow p) measurableSet_Ioo)
  change logDistSq p _ _ < _ at close'
  linarith

theorem exists_routing_approx (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ admissibleWindow p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ DigitCombination.SeparatedWindows p η Λ ∧ (∀ l ∈ Λ, joinShiftedUnit η l ⊆ U) ∧
      logDistSq p (indicatorWeight U) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) < ε :=
  exists_cellDecomposition hp hU h continuous_real_toNNReal isAdmissibleWeight.id2 hε

omit [Fact p.Prime] in
private theorem eq_sum_windowIndicator {Λ : Finset ℝ} (h : DigitCombination.SeparatedWindows p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ joinShiftedUnit η l, f μ = F l μ) (off : ∀ μ, (∀ l ∈ Λ, μ ∉ joinShiftedUnit η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * windowIndicator η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ joinShiftedUnit η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [on l hl μ hμ, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [windowIndicator, Set.indicator_of_notMem fun hμ' => e (DigitCombination.window_eq_of_mem_both h.hDisjoint7 hl' hl hμ' hμ)]]
    simp [windowIndicator, hμ]
  · rw [off μ fun l hl h => hμ ⟨l, hl, h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [windowIndicator, Set.indicator_of_notMem fun h => hμ ⟨l, hl, h⟩]).symm
private theorem identityIndicator_union_apply {Λ : Finset ℝ} (h : DigitCombination.SeparatedWindows p η Λ) (hl :
    l ∈ Λ) {μ : ℝ} (hμ : μ ∈ joinShiftedUnit η l) :
    (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ : ℝ) = μ := by
  rw [indicatorWeight, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).window_subset_Ico hμ).1)]
private theorem identityIndicator_union_eq_zero {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ joinShiftedUnit η l) :
    indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ = 0 := Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
private theorem integrable_pow_mul_window (n : ℕ) : Integrable (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) (logMeasure p) := by
  have : (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) = (joinShiftedUnit η l).indicator fun μ => μ ^ n := by
    funext μ
    by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, hμ]
  rw [this, joinShiftedUnit, integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem routing_union_moments {Λ : Finset ℝ} (h : DigitCombination.SeparatedWindows p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ,
    upperWindow η l ≤ lam) :
    logInner p (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) =
        ∑ l ∈ Λ, (upperWindow η l ^ 2 - lo η l ^ 2) / 2 ∧
    logIntegral p (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) = ∑ l ∈ Λ, (upperWindow η l - lo η l) ∧
    logDistSq p (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) ≤
        (η * lam) ^ 2 * (Λ.card * dyadicScale η) := by
  refine ⟨?_, ?_, ?_⟩
  · have parts := eq_sum_windowIndicator h (f := fun μ => indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ *
      indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ)
      (F := fun _ μ => μ ^ 2) (fun l hl μ hμ => by rw [identityIndicator_union_apply h hl hμ, sq]) fun μ hμ => by
        simp [identityIndicator_union_eq_zero hμ]
    rw [logInner, funext parts, integral_finsetSum _ fun l _ => integrable_pow_mul_window 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).window_indicator_moments.2.2
  · have parts := eq_sum_windowIndicator h (f := fun μ => indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ) (F := fun _ μ => μ)
      (fun l hl μ hμ => identityIndicator_union_apply h hl hμ) fun μ hμ => by simp [identityIndicator_union_eq_zero hμ]
    rw [logIntegral, funext parts, integral_finsetSum _ fun l _ => by simpa using integrable_pow_mul_window 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).window_indicator_moments.2.1
  · have int : ∀ l ∈ Λ, Integrable (fun μ => (η * lam) ^ 2 * (windowIndicator η l μ : ℝ)) (logMeasure p) := fun l _ =>
      ((window_indicator_admissible η l).integrable2 logMeasure_compl_Ico_eq_zero).const_mul _
    have total : ∫ μ, ∑ l ∈ Λ, (η * lam) ^ 2 * (windowIndicator η l μ : ℝ) ∂logMeasure p = (η * lam) ^ 2 * (Λ.card * dyadicScale η) := by
      rw [integral_finsetSum _ int, Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul, (h.par l hl).window_indicator_moments.1], Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts := eq_sum_windowIndicator h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
      (f := fun μ => (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) μ) ^ 2)
      (fun l hl μ hμ => by rw [identityIndicator_union_apply h hl hμ, window_sum_apply_of_mem h.hDisjoint7 (fun l =>
          (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [identityIndicator_union_eq_zero hμ, window_sum_apply_of_not_mem (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ : μ ∈ joinShiftedUnit η l
    · obtain ⟨-, hFirstPar, hSecondPar, hThirdPar, -⟩ := h.par l mem
      have top := hl l mem
      obtain ⟨low, high⟩ := hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [upperWindow] at top high
        rw [lo] at low ⊢
        have : η * l ≤ η * lam := mul_le_mul_of_nonneg_left (by nlinarith) hFirstPar.le
        nlinarith
    · simp [windowIndicator, hμ]

end AuxiliaryTheory.CoordinateModels
