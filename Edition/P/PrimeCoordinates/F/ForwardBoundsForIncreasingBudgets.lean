/- Reading edition
Establishes eventual forward bounds for prime powers and two scale budgets indexed by
strictly increasing positive integers.
-/

import P.PrimeCoordinates.T.ThreePointTowerShiftEstimates
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.R.RationalApproximationAndPrimeReduction
import P.PrimeCoordinates.M.ModularShiftApproximationBounds

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
variable [ArithmeticCore.Scales.logT]
open MetricCone TowerApproximation
theorem _root_.ArithmeticCore.Scales.eventually_forward_bounds_of_linear (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter,
        ∀ (p : PowerOfTwoConstraints C₀ s.J) (k k' : ℕ), 1 ≤ k →
        k < k' →
    TranscendenceBasisAlgSize s ((p.1 : ℕ) ^ n) (s.budget n C₀ k') (s.budget n C₀ k) := by
  filter_upwards [ArithmeticCore.Scales.eventually_integerLift_sizeParams n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_le_J 18 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with
    s eventually_sizeParams_of_large_radius ⟨_, _, base⟩ hIndexJ p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.base_proof n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.base_proof n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have hLeBudget : ∀ i, 1 ≤ i → s.base_proof n C₀ ≤ s.budget n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.two_le_budget _ _ _, s.two_le_budget _ _ _, fun X hX => (eventually_sizeParams_of_large_radius _ X
      (hLeBudget k' (by omega)) hX).2 p,
    fun Y hY => (eventually_sizeParams_of_large_radius _ Y (hLeBudget k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.budget n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.budget, Sc.budget]
    push_cast
    have pow : (1 : ℝ) ≤ s.base_proof n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.base_proof n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.base_proof n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.base_proof n C₀ : ℝ) ^ k * s.base_proof n C₀ := by gcongr
      _ ≤ (s.base_proof n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity)
        (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
