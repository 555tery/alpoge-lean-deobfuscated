/- Reading edition
Establishes eventual scale bounds and positivity of the base, with 400 times the logarithm
of its kth power plus two bounded by t² for admissible exponents.
-/

module
public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescent

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
theorem _root_.ArithmeticCore.canTransfer.eventually_scale_bounds : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter,
    ScaleBounds3 s := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_le_log 100 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_mul_log_pow_le_lambda 100 2 (ArithmeticCore.canTransfer.le_T_of_le_million
        (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_scale_pos] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace ScaleBounds3
variable {s : Sc} (h : ScaleBounds3 s)
include h
end ScaleBounds3
theorem _root_.ArithmeticCore.canTransfer.eventually_log_pow_add_two_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] (hm : m ≤ 2 *
        n + 51) : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ k ≤ m,
    400 * Real.log (s.base_proof n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_size_and_log_bounds n h,
    ArithmeticCore.canTransfer.eventually_le_log (400 * ((m + 1) * ((n + 4) * C₀ + 21)))
        (ArithmeticCore.canTransfer.mul_400_succ_prod_le_T n C₀ hm),
    ArithmeticCore.canTransfer.eventually_le_log 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.base_proof n C₀ := by
    have := Real.log_le_self (x := s.base_proof n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSizeBound at this
    linarith
  have hOneLePow : (1 : ℝ) ≤ s.base_proof n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.base_proof n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.base_proof n C₀ ^ (m + 1) :=
    calc ((s.base_proof n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.base_proof n C₀ * s.base_proof n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.base_proof n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.base_proof n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSizeBound n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSizeBound
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem _root_.ArithmeticCore.canTransfer.eventually_one_le_size_threshold (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, 1 ≤ s.base_proof n C₀ := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_size_and_log_bounds n h,
    ArithmeticCore.canTransfer.eventually_le_log 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSizeBound, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end AuxiliaryTheory.PrimeCoordinates.ImportedChain
