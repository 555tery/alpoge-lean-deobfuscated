/- Reading edition
Constructs stabilizer-fixed box witnesses whose projected cuts at six satisfy tower bounds
or approximate the current tower component under suitable smallness assumptions.
-/

module
public import P.PrimeCoordinates.T.TowerShiftConditionsAndBudgets
public import P.PrimeCoordinates.P.ProjectedTowerApproximationBounds
import P.PrimeCoordinates.S.StabilizerProjectionAtSix
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.T.TransferScaleGoodPrimeBounds
public import P.PrimeCoordinates.B.BoxWitnessConstruction

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.canTransfer.logT]
open MetricCone EquivariantPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} [W.IsDense]
private theorem _root_.ArithmeticCore.canTransfer.eventually_sqrt_le_inv_log_pow_mul_lam2 (c : ℝ) (b : ℕ)
    (hT : c ≤ ArithmeticCore.canTransfer.logT.T) : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ x : ℝ,
    x ≤ c * s.t * s.invLogPow (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.invLogPow b * s.lam := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_log_power_absorption c 1 (2 * b) hT,
    ArithmeticCore.canTransfer.eventually_invPowers_pos_antitone,
    ArithmeticCore.canTransfer.eventually_le_lambda 0 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.invLogPow b ^ 2 = s.invLogPow (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem _root_.ArithmeticCore.canTransfer.exists_box_witness (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] (hAlpha8 : 2 * a' + 5 ≤ ArithmeticCore.canTransfer.logT.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J)
    (W : ResidueClosureModel p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n →
    ∀ B : Box (s.budget n C₀ (ex n j + 1)) (s.budget n C₀ (ex n j)), ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
      (∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist z (s.lambdaNNReal • partitionValue W B.X ⊞₂ s.lambdaNNReal • T.G j E) ≤ 1) ∧
      (norm2 (fixedProj (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)) ≤ s.invLogPow a * s.lam →
        TaggedSlotIndex T j (s.invLogPow a' * s.lam) (orbitExtension B.pointAtSix (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_goodPrime_ge_seven2 h₀,
    ArithmeticCore.canTransfer.eventually_primePower_withinBounds n C₀,
    ArithmeticCore.canTransfer.eventually_budget_antitone_power n h₀,
    ArithmeticCore.canTransfer.eventually_scale_pos,
    ArithmeticCore.canTransfer.eventually_sqrt_le_inv_log_pow_mul_lam2 40 (a' + 1) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_log_power_absorption 3 0 a' (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_one_le_invLogPow_mul_lambda (a' + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_one_le_invLogPow_mul_lambda (2 * (a' + 1) + 1 + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))] with s hp ok sz ⟨ht, hLe3, _⟩ root last one one' p W _ T j hj B
  clear hAlpha8
  have hl : 0 < s.lam := by linarith
  have endpointCutWeight : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, hFixedPair, controlled_approx_of_same_point, main⟩ := exists_pair_fixed_tower_approximation (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [endpointCutWeight] at controlled_approx_of_same_point main
  refine ⟨z, hFixedPair, fun E hE => (controlled_approx_of_same_point E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.invLogPow (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem _root_.ArithmeticCore.canTransfer.exists_box_witness_step (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] (hAlpha8 : 4 * a' + 11 ≤ ArithmeticCore.canTransfer.logT.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J)
    (W : ResidueClosureModel p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n →
    ∀ (B : Box (s.budget n C₀ (ex n (j + 1) + 1)) (s.budget n C₀ 1)) (δ : ℝ) (yh), TowerSandwichBounds T j δ yh →
    ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
      (∀ E₁ E₂, PrimePowerApproximation s E₁ (lift2 B.X) → PrimePowerApproximation s E₂ (lift2 B.Y) → dist z (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.invLogPow a * s.lam → norm2 (fixedProj (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)) ≤ s.invLogPow a * s.lam →
        norm2 (fixedProj (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z))) ≤ s.invLogPow a * s.lam →
        ∀ E, PrimePowerApproximation s E (lift2 B.pointAtSix) → dist (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)) (T.q j E) ≤ s.invLogPow a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_goodPrime_ge_seven2 h₀,
    ArithmeticCore.canTransfer.eventually_primePower_withinBounds n C₀,
    ArithmeticCore.canTransfer.eventually_budget_antitone_power n h₀,
    ArithmeticCore.canTransfer.eventually_scale_pos,
    ArithmeticCore.canTransfer.eventually_sqrt_le_inv_log_pow_mul_lam2 320 b (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_sqrt_le_inv_log_pow_mul_lam2 572 c (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_log_power_absorption 17 0 a' (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_one_le_invLogPow_mul_lambda (2 * b + 1 + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_invPowers_pos_antitone,
    ArithmeticCore.canTransfer.eventually_le_log (2 * √(n + 1)) (ArithmeticCore.canTransfer.two_mul_sqrt_succ_le_T n)] with
    s hp ok sz ⟨ht, hLe3, _⟩ root hErrorBound13 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear hAlpha8
  have hl : 0 < s.lam := by linarith
  have endpointCutWeight : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, hFixedPair, controlled_approx_of_same_point, main⟩ := exists_fixed_box_with_cut_bound (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, endpointCutWeight] at controlled_approx_of_same_point main
  refine ⟨z, hFixedPair, fun E₁ E₂ h₁ h₂ => (controlled_approx_of_same_point E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.invLogPow (2 * b + 1 + 1) * s.lam with hx
  have hXLeScaledB : x ≤ s.invLogPow b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have hScaledBLeScaledC : s.invLogPow b * s.lam ≤ s.invLogPow c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have hScaledBLeLamMulT : s.invLogPow b * s.lam ≤ s.lam * s.t := by
    have : s.invLogPow b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := hErrorBound13 (22 * (s.invLogPow b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.invLogPow b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.invLogPow b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have hLastMulLe := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at hLastMulLe
  linarith
end AuxiliaryTheory.PrimeCoordinates
