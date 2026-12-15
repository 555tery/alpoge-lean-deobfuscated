/- Reading edition
Combines good approximations and local stabilizer projection estimates to establish
box-law lifts and descend from level parameter α to α − 1/k.
-/

module
public import P.PrimeCoordinates.R.RationalLiftsOfSplitLevelSteps
public import P.PrimeCoordinates.T.TowerBudgetsAndStabilizerApproximation
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.T.TransferUnitIntervalVarianceBounds
public import P.PrimeCoordinates.T.TransferSplitLevelApproximation
public import P.PrimeCoordinates.T.TransferRationalProjectionEstimates
public import P.PrimeCoordinates.T.TowerShiftAndProjectionTransfer
public import P.PrimeCoordinates.I.IntegerLiftAndBoxLawTransfer
public import P.PrimeCoordinates.L.LevelStepApproximationDescent

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.canTransfer.approximable_of_good_approx
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) x (y : A.M.F) (L : SampleDomain → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (partitionValue (𝒮 p).W)) → s.logSizeBound n C₀ ≤ z → BoxLaw s.J z L → IsRat d y (s.t + 1) D →
    GoodApprox 𝒮 ς e y x L → ς ≤ ε → e + s.invLambdaPow 1 ≤ ε → HasBoxLawLifts d 𝒮 x z ε D := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_approx_of_small_change (A := A) (n := n) h₀ 1 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_size_params_of_lower_bound n (C₀ := C₀) (by omega)]
    with s controlled_approx_of_same_point eventually_sizeParams_of_large_radius 𝒮 x y L z ς e ε D hx hz hL hy hl hSigmaLe he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (controlled_approx_of_same_point 𝒮 ς e _ x _ L' hx (eventually_sizeParams_of_large_radius z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.compare_of_coordinate_dependence g)).mono hSigmaLe he⟩
theorem _root_.ArithmeticCore.canTransfer.level_step_approximable_of_local_bounds (C₁ : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] [ArithmeticCore.canTransfer.Control (C : ℝ)] (hExp3 : 30 * C₁ + 79 ≤ ArithmeticCore.canTransfer.logT.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : SampleDomain → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSizeBound n C₀ ≤ z → BoxLaw s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (ForMostGoodPrimes ς fun p => dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (u p)) ≤ e) →
    (∀ p E, PrimePowerApproximation s E L → dist (stabilizerProj L (u p)) ((𝒮 p).T.interpolated j α E) ≤ s.invLambdaPow 1) →
    ς + s.invLambdaPow 1 ≤ ε → e + 4 * s.invLambdaPow 1 ≤ ε → ε ≤ 1 / 2 →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', hCPos6, hTransferBound⟩ := ArithmeticCore.canTransfer.exists_rational_projection_approx (n := n) hA h₀ (C₁ + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hTransferBound,
    ArithmeticCore.canTransfer.eventually_approx_bounded_radius (n := n) hA h₀ 1 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.approximable_of_good_approx (n := n) hA h₀,
    ArithmeticCore.canTransfer.eventually_size_params_of_lower_bound n (C₀ := C₀) (by omega),
    ArithmeticCore.canTransfer.eventually_invPowers_pos_antitone,
    ArithmeticCore.canTransfer.eventually_unitIntervalModel,
    ArithmeticCore.canTransfer.eventually_log_power_absorption n 0 1 (ArithmeticCore.canTransfer.linear_approach_le_t (n : ℝ)),
    ArithmeticCore.canTransfer.eventually_le_lambda 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))]
    with s hTransferBound hDistBound2 hLim3 eventually_sizeParams_of_large_radius ⟨_, invLogPow, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL hParam6 hD controlled_approx_of_same_point hu hSigmaLe he hε
  clear hExp3 hCPos6
  have invLambdaPow : s.invLambdaPow (C₁ + 1) ≤ s.invLambdaPow 1 := anti (by omega)
  have hw₀ : 0 ≤ dyadicScale s.etaOfScale := by linarith [hw.hLowerLe, hw.pos]
  obtain ⟨w', hProjectedBound, -, hDistLe17⟩ := hTransferBound 𝒮 L w _ D u hL.compare_of_coordinate_dependence hParam6 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : GoodApprox 𝒮 (ς + s.invLambdaPow 1) (e + 2 * s.invLambdaPow 1) w' (fun p => (𝒮 p).T.interpolated j α) L :=
    (controlled_approx_of_same_point.conj2 hDistLe17).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist_pushforward] at h₃
      linarith [dist_triangle (A.restrictValue p.1 w') ((𝒮 p).shiftIncrement (stabilizerProj L (u p))) ((𝒮 p).shiftIncrement ((𝒮 p).T.interpolated j α E))]
  have unit : √(n * dyadicScale s.etaOfScale) ≤ 1 := by
    have h₁ : s.invLogPow 1 ≤ 1 := by simpa [Sc.invLogPow] using invLogPow (Nat.zero_le 1)
    have h₂ : n * dyadicScale s.etaOfScale ≤ n * s.invLogPow 2 := by gcongr; exact hw.variance_le_two
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hDistBound2 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.growth_geodesic_moments_and_bounds j hj α hα E hE).1,
    (norm_levelStep_le _ hj hα hw₀ hE).trans unit, ((levelStep_symmetric _ hj hα).outputNode E hE).mean2⟩) (eventually_sizeParams_of_large_radius z L hz hL) (by linarith)
    (by linarith [pos 1]) hProjectedBound lift
  exact hLim3 𝒮 _ y L z _ _ ε _ (fun p => ⟨(levelStep_symmetric _ hj hα).eqv, levelStep_le_partitionElement _ hj hα⟩) hz hL hy hlift hSigmaLe (by linarith)
theorem _root_.ArithmeticCore.canTransfer.approximable_level_step_sub_inv (C₁ : ℝ) (κ : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] [ArithmeticCore.canTransfer.Control (C₁ : ℝ)] [ArithmeticCore.canTransfer.Control (C : ℝ)] (hAlpha8 : κ + 6 ≤ ArithmeticCore.canTransfer.logT.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSizeBound n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j α) (z / 2 + s.logSizeBound n C₀) ε₁ D₁ →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (halfExpFloor z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(dyadicScale s.etaOfScale) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j (α - 1 / k)) z (ε₁ + ε₂ + 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k + s.invLogPow (κ + 5))
      (D₁ + D₂ + s.residueRatio * Real.log (halfExpFloor z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hCPos6, hTransferEstimate⟩ := ArithmeticCore.canTransfer.exists_rat_split_level_approx (n := n) hA h₀ C₁ κ (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  obtain ⟨c₂, hConstantSpec, hTransferAux⟩ := ArithmeticCore.canTransfer.level_step_approximable_of_local_bounds (n := n) hA h₀ 4 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hTransferEstimate,
    hTransferAux,
    ArithmeticCore.canTransfer.eventually_split_scale_coords n (C₀ := C₀) (by omega),
    ArithmeticCore.canTransfer.exists_pair_approx_linear_combination n h₀ 1 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_size_params_of_lower_bound n (C₀ := C₀) (by omega),
    ArithmeticCore.canTransfer.eventually_size_and_log_bounds n (C₀ := C₀) (by omega),
    ArithmeticCore.canTransfer.eventually_level_tolerance_bounds (n := n) hn κ (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_sqrt_variance_bounds,
    ArithmeticCore.canTransfer.eventually_unitIntervalModel,
    ArithmeticCore.canTransfer.eventually_scaled_variance_bounds,
    ArithmeticCore.canTransfer.eventually_invLambda_le_invLogPow 16 (κ + 5) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_invPowers_pos_antitone,
    ArithmeticCore.canTransfer.eventually_mul_log_pow_le_lambda 2 κ (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 2 c₁ (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J (2 * C₁) 1 (ArithmeticCore.canTransfer.two_mul_le_T C₁) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_scale_pos,
    ArithmeticCore.canTransfer.eventually_le_log 8 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_goodPrimeCount_pos h₀]
    with s hTransferEstimate hTransferAux hSpec23 hloc eventually_sizeParams_of_large_radius ⟨hΔ, _⟩ ⟨weight_test_cost_bound, _⟩ ⟨_, hBound20⟩ hw ⟨_, slope⟩ hti ⟨_, invLogPow, pos, _⟩ hκ hc₁ hC₁
      ⟨_, hLe3, hLamPowLeJ⟩ ht hLogPowLe 𝒮 j k hj hk hkBound7 α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hDFirst hDSecond
  clear hAlpha8 hCPos6 hConstantSpec
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hEightLeJ : 8 ≤ s.J := ht.trans (hLe3.trans hLamPowLeJ)
  obtain ⟨hQ, -, hQAux⟩ := floor_exp_half_log_bounds (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have hScaleEstimate := centeredCoord_nearly_uniform (J := s.J) (z := z / 2 + s.logSizeBound n C₀) (by linarith) (by linarith) 0
  have sY := centeredCoord_nearly_uniform (J := s.J) (z := z - Real.log (halfExpFloor z)) (by linarith) (by linarith) 1
  obtain ⟨hSupport, hg, hSupportAux⟩ := hSpec23 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (branchSpace k v) (by
    simpa [branchSpace] using (Nat.cast_le.2 v.2.le).trans (hkBound7.trans hκ))
  choose E' hSupportAux using hSupportAux
  choose E₁ E₂ exists_uniform_multiplier_of_lifts controlled_approx_of_same_point hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.interpolated j (α - 1 / k)) ((𝒮 p).T.interpolated j (1 / k)) _ _
    (halfExpFloor z) (E' p) (levelStep_symmetric _ hj m₁) (levelStep_symmetric _ hj m₂) (levelStep_le_partitionElement _ hj m₁) (levelStep_le_partitionElement _ hj m₂) hScaleEstimate.compare_of_coordinate_dependence sY.compare_of_coordinate_dependence
    (eventually_sizeParams_of_large_radius z _ (by linarith) hSupport) (hSupportAux p).1 (hSupportAux p).2.1 (hSupportAux p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ hScaleEstimate
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, hParam6, hDistLe17⟩ := hTransferEstimate 𝒮 j k (halfExpFloor z) α ε₁ ε₂ D₁ D₂ ⟨_, _, hScaleEstimate.compare_of_coordinate_dependence, sY.compare_of_coordinate_dependence, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    exists_uniform_multiplier_of_lifts, fun p v => line_pair_approx_of_rename_error (by linarith) (exists_uniform_multiplier_of_lifts p) (controlled_approx_of_same_point p) (hg v)⟩ hj hk hkBound7 hQ (by linarith) hα hα' hε hDFirst hDSecond
  have hw₁ : 0 ≤ 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k := by have := hw.pos; positivity
  refine approximable_mono (hTransferAux 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) hSupport hParam6 ?_ hDistLe17 hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [add_powers_le_power_sum_succ (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : s.residueRatio * Real.log (halfExpFloor z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : s.t⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : s.invLogPow (κ + 5) ≤ s.t⁻¹ := by simpa [Sc.invLogPow] using invLogPow (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg (error_nonneg l₁ hLogPowLe) (error_nonneg l₂ hLogPowLe))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hBound20.trans inv, by linarith]
    linarith
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
