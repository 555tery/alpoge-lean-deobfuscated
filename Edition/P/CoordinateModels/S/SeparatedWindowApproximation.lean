/- Reading edition
Constructs separated geometric windows inside an open set and proves their weighted
indicators approximate a restricted continuous admissible weight in squared logarithmic
mean.
-/

module
public import P.PrimeCoordinates.T.TowerGeneratorCone
public import P.Auxiliary.G.GeometricScaleLadder
import P.PrimeCoordinates.L.LogCircleRigidityOfNormalizedScaling

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.ProjectionDecomposition
open PrimeCoordinates hiding ratio_const_of_sq_eq
open EffectiveMixedShimuraModelForm.ScaleAssembly

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance instIsFiniteMeasureLogMeasure : IsFiniteMeasure (logMeasure p) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
theorem logMeasure_compl_Ico_eq_zero : logMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 := NormalizedScaling.logMeasure_compl_Ico_eq_zero
theorem ae_not_mem_countable {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂logMeasure p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)

theorem lo_lt_hi2 (hη : 0 < η) (hl : 0 < l) : lo η l < upperWindow η l := by
  rw [lo, upperWindow]
  nlinarith
theorem window_bounds_of_subset (hη : 0 < η) (hl : 0 < l) (h : joinShiftedUnit η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ upperWindow η l ≤ p / 2 := (Set.Ioo_subset_Ioo_iff (lo_lt_hi2 hη hl)).1 h
theorem window_parameters_of_bounds (hp : 7 ≤ p) (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) (hl : 0 < l)
    (h : 2 ≤ lo η l ∧ upperWindow η l ≤ p / 2) :
    Orthogonal2 p η l := by
  rw [lo, upperWindow] at h
  exact ⟨hp, hη, eta_le_one_div_fifty, by nlinarith [h.1], by nlinarith [h.2]⟩

theorem window_sum_apply_of_mem {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l') (c : ℝ → ℝ≥0)
    (hl : l ∈ Λ) (hμ : μ ∈ joinShiftedUnit η l) : (∑ l ∈ Λ, c l • windowIndicator η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [windowIndicator, Set.indicator_of_notMem fun hμ' => e (DigitCombination.window_eq_of_mem_both hd hl' hl hμ' hμ)]]
  simp [windowIndicator, hμ]
theorem window_sum_apply_of_not_mem {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ joinShiftedUnit η l) :
    (∑ l ∈ Λ, c l • windowIndicator η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [windowIndicator, hμ l hl]

def discriminant_estimates_le_bound (p : ℕ) (η : ℝ) : ℕ := ⌈p / (ratio_const_of_sq_eq η - 1)⌉₊
open Classical in
def gradedFamily (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (discriminant_estimates_le_bound p η)).image (gridPoint2 1 η 2)).filter fun l => joinShiftedUnit η l ⊆ U
def exists_power_series_correction (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 := ∑ l ∈ gradedFamily p U η,
    g (lo η l) • windowIndicator η l

theorem window_subset_of_mem_centers (hl : l ∈ gradedFamily p U η) : joinShiftedUnit η l ⊆ U := by
  classical exact (Finset.mem_filter.1 hl).2
theorem exists_grid_index_of_mem (hl : l ∈ gradedFamily p U η) : ∃ k, gridPoint2 1 η 2 k = l := by
  classical
  obtain ⟨k, -, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, e⟩
theorem window_approx_eq_zero_outside (hμ : μ ∉ U) : exists_power_series_correction p U η g μ = 0 :=
  window_sum_apply_of_not_mem _ fun _ hl h => hμ (window_subset_of_mem_centers hl h)

section GridBounded
variable (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4)
include hη eta_le_one_div_fifty

theorem interior_center_pos (hl : l ∈ gradedFamily p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := exists_grid_index_of_mem hl
  have := one_pos.trans (ratio_bounds hη eta_le_one_div_fifty).1
  exact div_pos (by positivity) (by linarith)
theorem interior_windows_separated : ∀ l ∈ gradedFamily p U η, ∀ l' ∈ gradedFamily p U η, l < l' → upperWindow η l ≤ lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, rfl⟩ := exists_grid_index_of_mem hl
  obtain ⟨k', rfl⟩ := exists_grid_index_of_mem hl'
  rw [upper_centre, lo_centre eta_le_one_div_fifty]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ratio_bounds hη eta_le_one_div_fifty).1.le
    ((centre_strict_mono (by norm_num) hη eta_le_one_div_fifty two_pos).lt_iff_lt.1 h)) (by norm_num)
theorem interior_windows_admissible (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    DigitCombination.SeparatedWindows p η (gradedFamily p U η) :=
  ⟨fun _ hl => window_parameters_of_bounds hp hη eta_le_one_div_fifty (interior_center_pos hη eta_le_one_div_fifty hl)
    (window_bounds_of_subset hη (interior_center_pos hη eta_le_one_div_fifty hl) ((window_subset_of_mem_centers hl).trans hU)),
        interior_windows_separated hη eta_le_one_div_fifty⟩

theorem le_ratio_pow_window_count : (p : ℝ) ≤ ratio_const_of_sq_eq η ^ discriminant_estimates_le_bound p η := by
  have r := (ratio_bounds hη eta_le_one_div_fifty).1
  have many : p / (ratio_const_of_sq_eq η - 1) ≤ discriminant_estimates_le_bound p η := Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a := ratio_const_of_sq_eq η) (by linarith) (discriminant_estimates_le_bound p η)]

theorem window_approx_eq_nearby_value (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * ratio_const_of_sq_eq η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ exists_power_series_correction p U η g μ = g x := by
  classical
  obtain ⟨r₁, r₂, -⟩ := ratio_bounds hη eta_le_one_div_fifty
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r₁
  have pos : 0 < ratio_const_of_sq_eq η ^ k := by positivity
  have hLoCentre : lo η (gridPoint2 1 η 2 k) = 2 * ratio_const_of_sq_eq η ^ k := by rw [lo_centre eta_le_one_div_fifty, one_mul]
  have hNextCentre : upperWindow η (gridPoint2 1 η 2 k) = 2 * ratio_const_of_sq_eq η ^ (k + 1) := by rw [upper_centre, one_mul]
  have mem : μ ∈ joinShiftedUnit η (gridPoint2 1 η 2 k) := by
    rw [joinShiftedUnit, hLoCentre, hNextCentre]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm, by linarith⟩
  have short : 2 * ratio_const_of_sq_eq η ^ (k + 1) - 2 * ratio_const_of_sq_eq η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le, mul_le_mul_of_nonneg_left low hη.le]
  have lt : k < discriminant_estimates_le_bound p η := by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (le_ratio_pow_window_count hη eta_le_one_div_fifty))
    linarith [hμ.1, hμ.2]
  have sub : joinShiftedUnit η (gridPoint2 1 η 2 k) ⊆ U := fun x hx => ball (by
    rw [joinShiftedUnit, hLoCentre, hNextCentre] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨_, ?_, window_sum_apply_of_mem (interior_windows_separated hη eta_le_one_div_fifty) _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), sub⟩) mem⟩
  rw [hLoCentre, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hμ.1]

theorem combined_span_mono (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C) (μ : ℝ) :
    exists_power_series_correction p U η g μ ≤ C := by
  by_cases hμ : ∃ l ∈ gradedFamily p U η, μ ∈ joinShiftedUnit η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    obtain ⟨low, high⟩ := window_bounds_of_subset hη (interior_center_pos hη eta_le_one_div_fifty hl)
        ((window_subset_of_mem_centers hl).trans hU)
    refine (window_sum_apply_of_mem (interior_windows_separated hη eta_le_one_div_fifty) _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1, hμ.2]
  · exact (window_sum_apply_of_not_mem _ fun l hl h => hμ ⟨l, hl, h⟩).trans_le zero_le
end GridBounded

def clippedFloor (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem mesh_pos (n : ℕ) : 0 < clippedFloor n := by unfold clippedFloor; positivity
theorem mesh_lt_quarter (n : ℕ) : clippedFloor n < 1 / 4 := by
  have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rw [clippedFloor]
  linarith
theorem tendsto_mesh_zero : Tendsto clippedFloor atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 5
  rwa [zero_div] at this

theorem tendsto_indicator_of_off_grid (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * ratio_const_of_sq_eq (clippedFloor n) ^ k) :
    Tendsto (fun n => exists_power_series_correction p U (clippedFloor n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small : Tendsto (fun n => clippedFloor n * μ) atTop (𝓝 0) := by simpa using tendsto_mesh_zero.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x, hx, e⟩ := window_approx_eq_nearby_value (g := g) (mesh_pos n) (mesh_lt_quarter n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage, e]
    exact (sub (hx.trans hn)).2
  · simp only [window_approx_eq_zero_outside hμ, Set.indicator_of_notMem hμ, tendsto_const_nhds]

variable [Fact p.Prime]
theorem window_approx_admissible : isAdmissibleWeight p (exists_power_series_correction p U η g) :=
    DigitCombination.admissible_sum fun l _ => (window_indicator_admissible η l).smul _

theorem tendsto_scaled_step_integral (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : isAdmissibleWeight p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - exists_power_series_correction p U (clippedFloor n) g μ :
        ℝ) ^ 2 ∂logMeasure p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := logMeasure p) (f := fun _ => (0 : ℝ))
    (F := fun n μ => ((U.indicator g μ : ℝ≥0) - exists_power_series_correction p U (clippedFloor n) g μ : ℝ) ^ 2) (fun _ => (C : ℝ) ^ 2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      window_approx_admissible.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (logMeasure_compl_Ico_eq_zero (p := p))] with μ hμ
    have h₁ : ((U.indicator g μ : ℝ≥0) : ℝ) ≤ C := (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂ : (exists_power_series_correction p U (clippedFloor n) g μ : ℝ) ≤ C := combined_span_mono (mesh_pos n)
        (mesh_lt_quarter n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg, (exists_power_series_correction p U
        (clippedFloor n) g μ).coe_nonneg]
  · filter_upwards [ae_not_mem_countable (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * ratio_const_of_sq_eq (clippedFloor q.1) ^ q.2)] with μ hμ
    have := NNReal.tendsto_coe.2 (tendsto_indicator_of_off_grid hU hU' hg fun n k e => hμ ⟨(n, k), e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2

theorem exists_cellDecomposition (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : isAdmissibleWeight p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ DigitCombination.SeparatedWindows p η Λ ∧ (∀ l ∈ Λ, joinShiftedUnit η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) μ : ℝ) ^ 2 ∂logMeasure p < ε := by
  obtain ⟨n, hnLtEps, close⟩ := ((tendsto_mesh_zero.eventually_lt_const hε).and
    ((tendsto_scaled_step_integral hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨clippedFloor n, gradedFamily p U (clippedFloor n), hnLtEps, interior_windows_admissible (mesh_pos n) (mesh_lt_quarter n) hp hU',
    fun _ => window_subset_of_mem_centers, close⟩

end AuxiliaryTheory.CoordinateModels.ProjectionDecomposition
