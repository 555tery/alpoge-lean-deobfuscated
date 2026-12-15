/- Reading edition
Establishes smallness of budgets, prime-power approximations for lifted coordinates, and
tower norm bounds, then constructs rational approximations to partition sums and
stabilizer projections.
-/

module
public import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
public import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescent
import P.Auxiliary.C.ConeGenerationAndReduction
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.T.TransferScaleAndLogarithmBounds
public import P.PrimeCoordinates.T.TransferRationalProjectionEstimates
public import P.PrimeCoordinates.R.RationalApproximationAndReductionTransfer
public import P.PrimeCoordinates.I.IntegerLiftAndBoxLawTransfer
public import P.PrimeCoordinates.B.BudgetCoordinatesAndRationalLifts

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
namespace ScaleBounds3
variable {s : Sc} (h : ScaleBounds3 s)
include h
end ScaleBounds3
theorem _root_.ArithmeticCore.canTransfer.eventually_small_budget (n : ℕ) (h₀ : 10 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ k ≤ 2 * n + 51, Small2 s (s.budget n C₀ k) :=
  ArithmeticCore.canTransfer.eventually_log_pow_add_two_bound n (C₀ := C₀) (by omega) _ le_rfl
theorem _root_.ArithmeticCore.canTransfer.eventually_sizeParams_integerLift (n : ℕ) (h₀ : 10 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ k l, 1 ≤ k →
    SizeParams s n C₀ (lift2 (coord2 (s.budget n C₀ k) l)) := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_integerLift_sizeParams n (C₀ := C₀) (by omega),
    ArithmeticCore.canTransfer.eventually_one_le_size_threshold n (C₀ := C₀) (by omega)] with s hConstantCase2 hb k l hk
  refine hConstantCase2 _ _ (le_trans ?_ (budget_mono2 hb hk)) (nondegenerate_coord2 (s.two_le_budget n C₀ k) l)
  simp [Sc.budget]
theorem _root_.ArithmeticCore.canTransfer.eventually_coord_primePowerApprox (n : ℕ) (h₀ : 10 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ k l, 1 ≤ k → ∀ p : PowerOfTwoConstraints C₀ s.J,
    ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), PrimePowerApproximation s E (lift2 (coord2 (s.budget n C₀ k) l)) := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_sizeParams_integerLift n h₀,
    ArithmeticCore.canTransfer.eventually_exists_approx_of_size_params] with s hConstantCase2 hat k l hk using hat (hConstantCase2 k l hk)
theorem _root_.ArithmeticCore.canTransfer.eventually_tower_norm_le_one (n : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p}
    (T : TowerConstants2 W n s.lam s.etaOfScale), ∀ j ≤ n, ∀ E, Uniform2 E → norm2 (T.G j E) ≤ 1 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_scale_bounds,
    ArithmeticCore.canTransfer.eventually_log_power_absorption n 0 0 (ArithmeticCore.canTransfer.linear_approach_le_t (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (normOf_nonneg _), (T.G_norm_sq_and_gaussian_moments j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * dyadicScale s.etaOfScale ≤ j * s.invLogPow 2 := mul_le_mul_of_nonneg_left hs.variance_le_two (Nat.cast_nonneg _)
    _ ≤ n * s.invLogPow 1 := mul_le_mul hj' (hs.errorBound_antitone one_le_two) (hs.errorBound_pos _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.invLogPow] using hn
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
variable [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] [SMulCommClass RenamingGroup ℝ≥0 X]
end Cone
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.canTransfer.exists_rat_partition_sum_approx (c : ℕ)
    [ArithmeticCore.canTransfer.Control (C : ℝ)] (hExp3 : 3 * c + 10 ≤ ArithmeticCore.canTransfer.logT.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ {q : ℕ} [NeZero q] (W : SampleDomain → ZMod q) (u : A.M.F) (R D : ℝ),
    Uniform2 W → Small2 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ norm2 v ≤ norm2 u + s.lam * s.t / 20 + 2 ∧
      ForMostGoodPrimes (s.invLambdaPow 1) fun p : PowerOfTwoConstraints C₀ s.J => dist (A.restrictValue p.1 v) (A.restrictValue p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, hCPos6, hF⟩ := ArithmeticCore.canTransfer.exists_rat_approx_partitionElement hA 1 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hcNe6, hMeasurable2⟩ := ArithmeticCore.canTransfer.exists_rat_approx_add_reduction hA h₀ (c + 2) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_scale_bounds,
    hF,
    hMeasurable2,
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 1 (C₁ + 1) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))] with s hs hF hMeasurable2 hIndexJ q _ W u R D hW hq hu hR hD
  clear hExp3 hCPos6 hcNe6
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hFSpec, hEntropyLe⟩ := hF W hW.1 (by linarith [entropy_nonneg W])
  have hSmul := hFSpec.smul hA s.lambdaNNReal
  rw [hs.lambdaNNReal, ← pow_succ'] at hSmul
  have hl := hs.eventually_lam_pos
  have ht := hs.t_pos
  obtain ⟨v, hWitness, hNormV, red⟩ := hMeasurable2 u _ _ _ _ _ hu hSmul (hR.trans (hs.twice_pow_le (by omega)))
    (by linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.twice_pow_le (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.J_le_cube)) (by linarith [hs.J_le_cube])
  refine ⟨v, hWitness.mono le_rfl ?_, ?_, red.mono (hs.exceptionRate_antitone (by omega)) fun p hp => ?_⟩
  · linarith [hs.add_lam_pow_le_of_lt (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hPartNormLe : norm2 (partitionValue A.toEquivariantModel W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [normFromZero_partitionElement_sq hW.1]; linarith) (by positivity) |>.2
    have hSmulNormLe : norm2 (s.lambdaNNReal • F) ≤ s.lam * (s.t / 20 + s.invLambdaPow 1) := by
      rw [normOf_smul, hs.lambdaNNReal]
      gcongr
      linarith [norm_le_norm_add_dist F (partitionValue A.toEquivariantModel W)]
    linarith [norm_le_norm_add_dist v (u ⊞₂ s.lambdaNNReal • F), norm_box_le_add u (s.lambdaNNReal • F), hs.exceptionRate_le_one (c + 2), hs.lam_mul_exceptionRate_one]
  · have hReduceDist : dist (A.restrictValue p.1 (s.lambdaNNReal • F)) (s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ 1 := by
      rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.lambdaNNReal, ← reduce_partitionElement p.1 hW.1, ← hs.lam_mul_exceptionRate_one]
      gcongr
      exact (lipschitz_reduce p.1 _ _).trans hEntropyLe
    have := dist_box_eq_of_compatible (A.restrictValue p.1 u) (A.restrictValue p.1 (s.lambdaNNReal • F)) (A.restrictValue p.1 u) (s.lambdaNNReal • partitionValue (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.restrictValue p.1 v) (A.restrictValue p.1 u ⊞₂ A.restrictValue p.1 (s.lambdaNNReal • F))
      (A.restrictValue p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W), hs.exceptionRate_le_one (c + 2)]
theorem _root_.ArithmeticCore.canTransfer.exists_rat_stabilizerProj_approx (r k c : ℕ) (hk : 1 ≤ k)
    [ArithmeticCore.canTransfer.Control (C : ℝ)] (hAlpha8 : r + 1 ≤ ArithmeticCore.canTransfer.logT.al) (hExp3 : 30 * k + 79 ≤ ArithmeticCore.canTransfer.logT.be) (hCLeBe : c + 3 * k + 17 ≤ ArithmeticCore.canTransfer.logT.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) {Γ : Type} (Z : SampleDomain → Γ)
    {q : ℕ} [NeZero q] (W : SampleDomain → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → Uniform2 W → Small2 s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ ForMostGoodPrimes (2 * s.invLambdaPow 1) fun p =>
      dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj Z (s.rho2 r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W))) ≤
        s.t ^ r * dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo p)) + 3) := by
  obtain ⟨C₁, hCPos6, hMeasurable2⟩ := ArithmeticCore.canTransfer.exists_rat_partition_sum_approx hA h₀ (k + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hcNe6, hBound⟩ := ArithmeticCore.canTransfer.exists_rational_projection_approx (n := n) hA h₀ (k + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_scale_bounds,
    hMeasurable2,
    hBound,
    ArithmeticCore.canTransfer.eventually_mul_log_pow_le_lambda 4 r (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 1 (c + C₁ + 2) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))]
    with s hs hMeasurable2 hBound hr hIndexJ 𝒮 Γ Z q _ W y yo hDataZ hW hq hy
  clear hAlpha8 hExp3 hCLeBe hCPos6 hcNe6
  have hySmul := hy.smul hA (s.rho2 r)
  rw [hs.rho2] at hySmul
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.eventually_lam_pos m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.twice_pow_le (show 2 ≤ k + 1 by omega), hs.hundred_mul_lam_pow_le_of_lt (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hLamPowLe : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.twice_pow_le (show c + 1 ≤ c + C₁ + 1 by omega), hs.hundred_mul_lam_pow_le_of_lt (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_lam_pow (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.twice_pow_le (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.eventually_lam_pos (pow_pos hs.t_pos 2)
  obtain ⟨v, hWitness, -, hvBound⟩ := hMeasurable2 W _ _ _ hW hq hySmul (by linarith) (by linarith [hs.one_le_lam_pow C₁])
  obtain ⟨w, hw, -, hwBound⟩ := hBound 𝒮 Z v _ _ (fun p => s.rho2 r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W) hDataZ hWitness (by linarith)
    (by linarith [hs.J_le_twice_sq])
  refine ⟨w, hw.mono hrange ?_, (hvBound.conj2 hwBound).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hLamPowLe _).trans (hs.add_lam_pow_le_of_lt (by omega) (by omega))
  · linarith [hs.exceptionRate_antitone (show 1 ≤ k + 1 by omega)]
  · have := dist_box_eq_of_compatible (A.restrictValue p.1 (s.rho2 r • y)) (s.lambdaNNReal • partitionValue (A.res p.1) W) (s.rho2 r • (𝒮 p).shiftIncrement (yo p))
      (s.lambdaNNReal • partitionValue (A.res p.1) W)
    rw [dist_self, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.rho2, ← ArithmeticModel.reduce_smul] at this
    have hCombEq : (𝒮 p).shiftIncrement (s.rho2 r • yo p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W W) =
        s.rho2 r • (𝒮 p).shiftIncrement (yo p) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W := by
      rw [ImportedHeightTransferSite.pushforward_add, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_partitionElement _ hW.1]
    have h₂ := hp.2
    rw [hCombEq] at h₂
    linarith [hp.1, hs.exceptionRate_le_one (k + 1), dist_triangle (A.restrictValue p.1 v)
      (A.restrictValue p.1 (s.rho2 r • y) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W) (s.rho2 r • (𝒮 p).shiftIncrement (yo p) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W)]
end AuxiliaryTheory.PrimeCoordinates.ImportedChain
