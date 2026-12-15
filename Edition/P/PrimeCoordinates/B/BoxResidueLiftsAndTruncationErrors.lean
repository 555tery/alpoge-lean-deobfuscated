/- Reading edition
Shows eventually that boxes admit invariant independent residue lifts compatible with
shifts, that close inputs give close tower points, and that constrained and Gaussian
truncation errors stay below the exception rate.
-/

module
public import P.PrimeCoordinates.C.ConstrainedLineShiftTransfer
public import P.PrimeCoordinates.C.ContractionScaleAndBudgetBounds
public import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
import P.PrimeCoordinates.E.EvaluationTransferConstruction
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.G.GaussianMomentTruncationTransfer
public import P.PrimeCoordinates.T.TransferScaleIteratedContractionEstimates
public import P.PrimeCoordinates.I.IntegerLiftAndBoxLawTransfer
public import P.PrimeCoordinates.L.LiftedShiftAndTruncationEstimates

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
section PrimePowerApproximation
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end PrimePowerApproximation
theorem _root_.ArithmeticCore.canTransfer.eventually_exists_box_residue_lift (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter,
        ∀ (p : PowerOfTwoConstraints C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.budget n C₀ (k + 1)) (s.budget n C₀ k), ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n),
        PrimePowerApproximation s E (lift2 B.Y) ∧
      Indep B.X (pair2 B.Y E) ∧ (∀ v, rename2 (B.g v) E = E) ∧ ∀ v ≤ s.floorJPower C₀ + 1,
      prob (fun ω => upper_companion p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ upper_companion p.1 n (shift2 B.X
          (fun ω => v * lift2 B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_integerLift_sizeParams n (C₀ := C₀) (by omega),
    ArithmeticCore.canTransfer.eventually_exists_approx_of_size_params,
    ArithmeticCore.canTransfer.eventually_budget_ratio_le n h₀,
    ArithmeticCore.canTransfer.eventually_le_J 2 (ArithmeticCore.canTransfer.le_T_of_le_million
        (by norm_num))] with s eventually_sizeParams_of_large_radius hat wrap hIndexJ p k hk B
  obtain ⟨hX, hY, hi⟩ := nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts (s.two_le_budget _ _ _) (s.two_le_budget _ _ _))
  obtain ⟨E₀, hEZero⟩ := hat (eventually_sizeParams_of_large_radius _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hAlgE, hApproxE⟩ := exists_invariant_box_approximation B hEZero
  refine ⟨E, hE, hAlgE, hApproxE, fun v hv => (shift_lift_error_le hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.floorJPower C₀ + 1 : ℕ) * (s.budget n C₀ k : ℝ)) / s.budget n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem _root_.ArithmeticCore.canTransfer.eventually_tower_dist_le_one (n C₀ : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] : ∀ᶠ s :
        Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W :
        ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.etaOfScale), ∀ j < n, ∀ L L', Uniform2 L → Uniform2 L' → prob (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_entropy_error_le 2 (ArithmeticCore.canTransfer.affineLineGrading
      (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_log_prime_power_le n C₀,
    ArithmeticCore.canTransfer.eventually_variance_and_scale_le,
    ArithmeticCore.canTransfer.eventually_le_lambda 8 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_le_J 2 (ArithmeticCore.canTransfer.le_T_of_le_million
        (by norm_num))] with s conditionalEntropy_le_error_bound log ⟨_, hi⟩ hl hIndexJ p W _
    T j hj L L' hL hL' h
  have hInvCubeLeHalf : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have controlled_approx_of_same_point := dist_le_of_close_partitions (T.q_equivariant j hj).eqv (app_le_app_iff.1
      (T.q_le_integrated_column_dimension j hj)) hL hL' h hInvCubeLeHalf
  have hLogBound := conditionalEntropy_le_error_bound _ _ (by positivity) le_rfl (log p)
  have small : s.invLambdaPow 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at controlled_approx_of_same_point
  refine controlled_approx_of_same_point.trans (le_trans ?_ (hLogBound.trans small))
  gcongr
  nlinarith
theorem _root_.ArithmeticCore.canTransfer.eventually_constrained_trunc_error_le (n C₀ : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter,
        ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.etaOfScale), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 →
        ∀ E₁ E₂ c, Uniform2 (pair2 E₁ E₂) →
    dist (constrainedValue T j E₁ E₂ c) ((constrainedValue T j E₁ E₂ c).truncate2 a) ≤ s.invLambdaPow 17 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_dist_truncate_le_rate 17
      (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_variance_and_scale_le,
    ArithmeticCore.canTransfer.eventually_scale_pos,
    ArithmeticCore.canTransfer.eventually_le_log (1600 * (n + 1)) (ArithmeticCore.canTransfer.mul_1600_succ_le_T
        n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := nondegenerate_line_point_pair hE c
  obtain ⟨h₁, h₂, -⟩ := nondegenerate_pair_iff.1 hL
  have hG : norm2 (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.G_norm_sq_and_gaussian_moments j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : norm2 (constrainedValue T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (normOf_nonneg _) (by linarith)
    linarith [norm_box_le_add (T.q j (linearCombo E₁ E₂ c)) (upperScaleNN s.etaOfScale s.lam • T.G j E₂),
        normOf_smul (upperScaleNN s.etaOfScale s.lam) (T.G j E₂),
      T.q_norm_le j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.q_join_G_gaussian_moments j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
theorem _root_.ArithmeticCore.canTransfer.eventually_gaussian_trunc_error_le : ∀ᶠ s :
    Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ {L : Type} [CompleteValuedLattice L] (x : Filtration2 L) (a : ℝ≥0),
    HasGaussianMoments x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * norm2 x ^ 2 ≤ a ^ 2 → upperScaleNN s.etaOfScale s.lam * dist x (x.truncate2 a) ≤ s.invLambdaPow 17 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_dist_truncate_le_rate 19
      (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_lambda_power_absorption 2 1 17 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_variance_and_scale_le,
    ArithmeticCore.canTransfer.eventually_scale_pos] with s clip invLambdaPow ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have controlled_approx_of_same_point := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi controlled_approx_of_same_point dist_nonneg (by linarith)).trans (by simpa using invLambdaPow)
end AuxiliaryTheory.PrimeCoordinates.EventMeasure
