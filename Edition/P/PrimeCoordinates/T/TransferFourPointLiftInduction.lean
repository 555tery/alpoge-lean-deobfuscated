/- Reading edition
Connects the explicit ABC condition to uniform coordinate approximation and uses
four-point hypotheses to propagate bounded input lifts from level j to level j + 1.
-/

module
public import P.PrimeCoordinates.O.OffCoordinateLiftsAndInitialStates
public import P.PrimeCoordinates.T.TowerBudgetsAndStabilizerApproximation
import P.Auxiliary.C.ConeGenerationAndReduction
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.T.TransferBudgetAndStabilizerEstimates
public import P.PrimeCoordinates.T.TransferScaleAndLogarithmBounds
public import P.PrimeCoordinates.T.TransferInitialSumProductState
public import P.PrimeCoordinates.T.TransferRationalProjectionEstimates
public import P.PrimeCoordinates.B.BoxWitnessAndTowerStepTransfer
public import P.PrimeCoordinates.T.TowerShiftAndProjectionTransfer
public import P.PrimeCoordinates.R.RationalApproximationAndReductionTransfer
public import P.PrimeCoordinates.T.TransferLiftAndCoordinateHypotheses
public import P.PrimeCoordinates.C.CoordinateApproximationInductionStep

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.canTransfer.residue_zero_iff_exists_nsmul {j : ℕ} (hj : j < n) (a' : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] [ArithmeticCore.canTransfer.Control (C : ℝ)] (hAlpha8 : 7 * a' + 17 ≤ ArithmeticCore.canTransfer.logT.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ ArithmeticCore.canTransfer.logT.be → ∃ C' : ℕ, C' = c + 192 ∧ (ArithmeticCore.canTransfer.ExplicitAbc d n C₀ j a c → ArithmeticCore.canTransfer.HasUniformCoordinateApproximation d n C₀ j a' C')) := by
  obtain ⟨r, a₁, hCPos6, hcNe6, hloc⟩ := ArithmeticCore.canTransfer.exists_scales_for_nondegenerate_pair n h₀ (a' + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c hExp3 => ?_⟩
  obtain ⟨C', hC10, hInfLeRight⟩ := ArithmeticCore.canTransfer.exists_rat_stabilizerProj_approx (n := n) hA h₀ r 3 c (by omega) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_scale_bounds,
    h,
    hloc,
    hInfLeRight,
    ArithmeticCore.canTransfer.wittAdditionPullback (n := n) hA h₀ 4 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_next_budget_bound n h₀,
    ArithmeticCore.canTransfer.eventually_small_budget n h₀,
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 1 C' (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_one_le_invLogPow_mul_lambda (a₁ + a' + 2) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_invLambda_le_invLogPow 3 (a' + 1) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))] with s hs h hloc hInfLeRight hcop hper small hIndexJ one invLambdaPow 𝒮
  clear hAlpha8 hExp3 hCPos6 hcNe6 hC10
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := mostPrimes_choice shadow
  have hl := hs.eventually_lam_pos
  obtain ⟨l', ne⟩ := exists_digitIndex_ne_pair (s.budget n C₀ (ex n (j + 1) + 1)) (digitIndex (s.budget n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := exists_box_of_distinct_indices (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ _) ne
  have hXY := B.exists_uniform_multiplier_of_lifts (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ _)
  obtain ⟨hX, hY, ind⟩ := nondegenerate_pair_iff.1 hXY
  have hW : Uniform2 (shift2 B.X (lift2 B.Y)) :=
    nondegenerate_shift_of_indep hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, hwBound⟩ := hInfLeRight 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (ex_add_one_le n j)) hy
  have wittAdditionPullback := hcop 𝒮 w _ _ (fun p => stabilizerProj B.Y (s.rho2 r • yo p B.X ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W (shift2 B.X (lift2 B.Y)))) hw le_rfl
    (by linarith [hs.J_le_twice_sq])
  refine ⟨B.secondIndex, w, hw, ((shadow.conj2 hwBound).conj2 wittAdditionPullback).mono ?_ ?_⟩
  · linarith [hs.hundred_mul_errorBound_succ_le a', hs.errorBound_antitone (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.errorBound_pos (a' + 1),
      hs.exceptionRate_antitone (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, hShare, controlled_approx_of_same_point⟩, hp₁⟩, hp₂⟩
  have weight : s.t ^ r * dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo p B.X)) ≤ s.invLogPow (a₁ + a' + 2) * s.lam := by
    rw [← hs.t_pow_mul_errorBound_add r, mul_assoc]
    exact mul_le_mul_of_nonneg_left controlled_approx_of_same_point (pow_pos hs.t_pos r).le
  have hMulLe := mul_le_mul_of_nonneg_right (hs.errorBound_antitone (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have hLeftEstimate := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hRightEstimate := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hEtaBound2 := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_succ_le a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh hShare).mono (by linarith)) hXY (by linarith [hs.exceptionRate_le_one 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + s.invLogPow (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [ImportedHeightTransferSite.dist_pushforward]
  exact hyh E hE
theorem _root_.ArithmeticCore.canTransfer.exists_transfer_parameters {j : ℕ} (hj : j < n) (a' : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] [ArithmeticCore.canTransfer.Control (C : ℝ)] (hAlpha8 : 5 * a' + 17 ≤ ArithmeticCore.canTransfer.logT.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ ArithmeticCore.canTransfer.logT.be → ∃ C' : ℕ, C' = c + 380 ∧ (ArithmeticCore.canTransfer.HasUniformCoordinateApproximation d n C₀ j a c → ArithmeticCore.canTransfer.HasBoundedInputLifts d n C₀ j a c → ArithmeticCore.canTransfer.FourPointHypotheses d n C₀ j a' C')) := by
  obtain ⟨a₁, hCPos6, hloc⟩ := ArithmeticCore.canTransfer.exists_box_witness_step n h₀ (a' + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hExp3 => ?_⟩
  obtain ⟨C₁, hcNe6, hApprox⟩ := ArithmeticCore.canTransfer.exists_rat_approx_add_reduction hA h₀ 4 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hC10, hQ⟩ := ArithmeticCore.canTransfer.exists_rat_near_stabilizerProj (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_scale_bounds,
    h,
    h',
    hloc,
    hApprox,
    hQ,
    ArithmeticCore.canTransfer.eventually_small_budget n h₀,
    ArithmeticCore.canTransfer.eventually_sizeParams_integerLift n h₀,
    ArithmeticCore.canTransfer.eventually_coord_primePowerApprox n h₀,
    ArithmeticCore.canTransfer.eventually_one_le_size_threshold n (C₀ := C₀) (by omega),
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 1 (c + 1) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_one_le_invLogPow_mul_lambda (a₁ + a' + 2) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_invLambda_le_invLogPow 1 (a' + 1) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))]
    with s hs h h' hloc hApprox hQ small eventually_sizeParams_of_large_radius hat base hIndexJ one invLambdaPow 𝒮
  clear hAlpha8 hExp3 hCPos6 hcNe6 hC10
  set δ := s.invLogPow (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := mostPrimes_choice shadow
  have hl := hs.eventually_lam_pos
  have hq := s.two_le_budget n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := exists_digitIndex_ne_pair (s.budget n C₀ 1) (digitIndex (s.budget n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := exists_box_of_distinct_indices hq (s.two_le_budget n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (lift2 B.Y) (eventually_sizeParams_of_large_radius 1 B.secondIndex le_rfl)
    fun ω => (abs_integerLift_le_modulus _ ω).trans (by exact_mod_cast budget_mono2 base (one_le_ex n j))
  have hSmul := hG.smul hA s.lambdaNNReal
  rw [hs.lambdaNNReal, ← pow_succ'] at hSmul
  have range : 4 * (s.lam * (s.t + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * (s.t + 1) ≤ s.lam * s.t ^ 2 := by gcongr; linarith [hs.hundred_mul_t_le_sq, hs.t]
    linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.twice_pow_le (show 2 ≤ 4 by omega), hs.one_le_lam_pow 2]
  have hc := hs.twice_pow_le (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, hzDist⟩ := hApprox y _ _ _ _ _ hy hSmul le_rfl (by linarith [hs.one_le_lam_pow 4])
    (by linarith [hs.J_le_cube]) (by linarith [hs.J_le_cube])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.hundred_mul_lam_pow_le_of_lt (show c + 1 < c + C₁ + 2 by omega), hs.hundred_mul_lam_pow_le_of_lt (show C₁ < c + C₁ + 2 by omega),
      hs.one_le_lam_pow (c + C₁ + 2)]
  have hExists : ∀ p, ∃ localLift : (𝒮 p).W.M.F, Invariant2 (pair2 B.X B.Y) localLift ∧ (TowerSandwichBounds (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, PrimePowerApproximation s E₁ (lift2 B.X) → PrimePowerApproximation s E₂ (lift2 B.Y) →
        dist localLift (yh p E₁ ⊞₂ s.lambdaNNReal • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.invLogPow a₁ * s.lam → norm2 (fixedProj (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B localLift)) ≤ s.invLogPow a₁ * s.lam →
        norm2 (fixedProj (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B localLift))) ≤ s.invLogPow a₁ * s.lam → ∀ E, PrimePowerApproximation s E (lift2 B.pointAtSix) →
        dist (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B localLift)) ((𝒮 p).T.q j E) ≤ s.invLogPow (a' + 1) * s.lam)) := fun p => by
    by_cases mid : TowerSandwichBounds (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fixedByStabilizer_zero _, fun h => absurd h mid⟩
  choose localLift fix hCloseAndLast using hExists
  obtain ⟨w, hw, -, -, hwBound⟩ := hQ 𝒮 B z _ localLift hq (s.two_le_budget n C₀ _) (small _ (ex_add_one_le n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.hundred_mul_lam_pow_le_of_lt (show 4 < 5 by omega), hs.one_le_lam_pow 4]) fix
  refine ⟨B.firstIndex, w, hw, ForMostGoodPrimes.mono (((shadow.conj2 lift).conj2 hzDist).conj2 hwBound) ?_ ?_⟩
  · linarith [hs.hundred_mul_errorBound_succ_le a', hs.errorBound_antitone (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.errorBound_pos (a' + 1),
      hs.exceptionRate_antitone (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, controlled_approx_of_same_point⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := hCloseAndLast p mid
  obtain ⟨E₁, hEOne⟩ := hat _ B.firstIndex (Nat.le_add_left 1 _) p
  obtain ⟨E₂, hETwo⟩ := hat 1 B.secondIndex le_rfl p
  have hz₀ : dist (A.restrictValue p.1 z) ((𝒮 p).shiftIncrement (localLift p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ hEOne hETwo
    rw [← (𝒮 p).dist_pushforward, ImportedHeightTransferSite.pushforward_add, ImportedHeightTransferSite.pushforward_smul, dist_comm] at h₁
    have h₂ := dist_box_eq_of_compatible (A.restrictValue p.1 y) (A.restrictValue p.1 (s.lambdaNNReal • G)) ((𝒮 p).shiftIncrement (yh p E₁))
      (s.lambdaNNReal • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E₂))
    rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.lambdaNNReal, ← ArithmeticModel.reduce_smul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ hETwo) hl.le
    linarith [controlled_approx_of_same_point E₁ hEOne, hs.exceptionRate_le_one 4, dist_triangle4 (A.restrictValue p.1 z) (A.restrictValue p.1 y ⊞₂ A.restrictValue p.1 (s.lambdaNNReal • G))
      ((𝒮 p).shiftIncrement (yh p E₁) ⊞₂ s.lambdaNNReal • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E₂)) ((𝒮 p).shiftIncrement (localLift p))]
  have hLeftEstimate := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hRightEstimate := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hEtaBound2 := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_succ_le a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.rename2 (loc_integerLift (nondegenerate_coord2 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.q_equivariant j hj).eqv _ _ hE.1, ← (𝒮 p).dist_pushforward, ImportedHeightTransferSite.pushforward_group_smul] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
theorem _root_.ArithmeticCore.canTransfer.is_unit_of_componentwise_is_unit {j : ℕ} (hj : j < n) (a' : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] [ArithmeticCore.canTransfer.Control (C : ℝ)] (hAlpha8 : 2 * a' + 5 ≤ ArithmeticCore.canTransfer.logT.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ ArithmeticCore.canTransfer.logT.be → ∃ C' : ℕ, C' = c + 258 ∧ (ArithmeticCore.canTransfer.FourPointHypotheses d n C₀ j a c → ArithmeticCore.canTransfer.HasBoundedInputLifts d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, hCPos6, hloc⟩ := ArithmeticCore.canTransfer.exists_projection_approx_next_level n h₀ (a' + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c hExp3 => ?_⟩
  obtain ⟨C', hcNe6, hInfLeRight⟩ := ArithmeticCore.canTransfer.exists_rat_stabilizerProj_approx (n := n) hA h₀ r 5 c (by omega) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_scale_bounds,
    h,
    hloc,
    hInfLeRight,
    ArithmeticCore.canTransfer.eventually_approx_bounded_radius (n := n) hA h₀ 1 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_small_budget n h₀,
    ArithmeticCore.canTransfer.eventually_tower_norm_le_one n,
    ArithmeticCore.canTransfer.eventually_one_le_invLogPow_mul_lambda (a' + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_invLambda_le_invLogPow 2 (a' + 1) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))] with s hs h hloc hInfLeRight hDistBound2 small hG one invLambdaPow 𝒮 V eventually_sizeParams_of_large_radius hV
  clear hAlpha8 hExp3 hCPos6 hcNe6
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.eventually_lam_pos
  have hq := s.two_le_budget n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := eventually_sizeParams_of_large_radius.1
  obtain ⟨g, l', hgl, move⟩ := exists_rename_coord_outside (s.budget n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.q_equivariant j hj).eqv) (loc_integerLift (nondegenerate_coord2 hq l).1) g
  rw [show rename2 g (lift2 (coord2 _ l)) = lift2 (coord2 _ l') from congrArg lift2 move] at lift'
  have hX := nondegenerate_coord2 hq l'
  have ind := indep_of_disjoint_supports (coord_dependsOn_singleton _ l') hI (Finset.disjoint_singleton_left.2 hgl)
  choose E₀ hApproximation7 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind eventually_sizeParams_of_large_radius hV
  obtain ⟨w, hw, hwBound⟩ := hInfLeRight 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) eventually_sizeParams_of_large_radius.1 (nondegenerate_shift_of_indep hX ind) (small _ (ex_add_one_le n _))
    (hy.g hA g)
  have hLambdaNe : s.lambdaNNReal ≠ 0 := fun e => hl.ne' (by rw [← hs.lambdaNNReal, e, NNReal.coe_zero])
  have hScaled : GoodApprox 𝒮 (2 * s.invLogPow (a' + 1)) (5 * s.invLogPow (a' + 1)) (s.lambdaNNReal⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine ForMostGoodPrimes.mono (ForMostGoodPrimes.conj2 lift' hwBound) (by linarith [hs.errorBound_antitone (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : s.t ^ r * dist (A.restrictValue p.1 (g • y)) ((𝒮 p).shiftIncrement ((𝒮 p).T.q j (E₀ p))) ≤ s.invLogPow (a' + 1) * s.lam := by
      rw [← hs.t_pow_mul_errorBound_add r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (hApproximation7 p)) (pow_pos hs.t_pos r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).dist_pushforward, ImportedHeightTransferSite.pushforward_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := MetricCone.dist_smul_smul s.lambdaNNReal (A.restrictValue p.1 (s.lambdaNNReal⁻¹ • w)) ((𝒮 p).shiftIncrement ((𝒮 p).T.G (j + 1) E))
    rw [ArithmeticModel.reduce_smul, smul_smul, mul_inv_cancel₀ hLambdaNe, one_smul, hs.lambdaNNReal, ← ArithmeticModel.reduce_smul] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have hScalePos := hs.hundred_mul_errorBound_le_one a'.succ_pos
  obtain ⟨G, hGIndep, hGSpec⟩ := hDistBound2 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.G_norm_sq_and_gaussian_moments _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.up_symmetric _ hj).outputNode E hE).mean2⟩) eventually_sizeParams_of_large_radius (by linarith) (by linarith)
    (hw.smul hA s.lambdaNNReal⁻¹) hScaled
  refine ⟨G, hGIndep.mono le_rfl ?_, hGSpec.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lambdaNNReal]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.one_le_height)
  all_goals linarith [hs.hundred_mul_errorBound_succ_le a', hs.errorBound_pos (a' + 1), hs.exceptionRate_pos 1]
end AuxiliaryTheory.PrimeCoordinates.ImportedChain
