/- Reading edition
States for the transfer scale regime that λ^c times the Ackermann-type bound is eventually
dominated by the exception rate, and that all admissible primes eventually satisfy the
tower parameter conditions.
-/

module
public import P.PrimeCoordinates.S.StabilizerProjectionErrorBounds
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.I.IntegerLiftAndBoxLawTransfer
public import P.PrimeCoordinates.T.TowerScaleAndBudgetBounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
theorem _root_.ArithmeticCore.canTransfer.eventually_scaled_bound_le_exception (c : ℕ)
    (hExp3 : 4 * c + 1 ≤ ArithmeticCore.canTransfer.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, s.lam ^ c * ackermannBound2 s ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_entropy_error_le c (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_le_J 0 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s h h0
  clear hExp3
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.ArithmeticCore.canTransfer.eventually_good_prime_parameters (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J, ParameterSet s n C₀ p.1 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_le_J 10 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_scale_pos,
    ArithmeticCore.canTransfer.eventually_le_log (n + 1) (ArithmeticCore.canTransfer.n_add_one_le_t n),
    ArithmeticCore.canTransfer.eventually_mul_log_pow_le_lambda 1 2 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_scaled_bound_le_exception 3 (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_le_lambda 16 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_size_and_log_bounds n (by omega : 1 ≤ C₀),
    ArithmeticCore.canTransfer.eventually_mul_log_pow_le_lambda ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (ArithmeticCore.canTransfer.two_mul_n_add_fifty_two_mul_bound_le_t n C₀) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_le_log ((n + 4) * C₀ + 21) (ArithmeticCore.canTransfer.n_add_four_mul_c_add_twenty_one_le_t n C₀)]
    with s hIndexJ ⟨ht, hLe3, hLamPowLeJ⟩ hn hsq hκ hKappa11 ⟨_, hSecond8, hbase⟩ hLogBound28 hc p
  set b : ℝ := (s.base_proof n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have hTenMulJFifthLeTwentieth : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    hTenMulJFifthLeTwentieth.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have hBudgetCastEq : ∀ k, (s.budget n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.budget, hb]
  have hOneLeBPow : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hIndexJ, ht, hn, hLe3, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.invLambdaPow 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * ackermannBound2 s ≤ s.lam * s.lam ^ 2 * ackermannBound2 s := by gcongr; exact ackermann_bound_nonneg s
      _ = s.lam ^ 3 * ackermannBound2 s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.budget n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [hBudgetCastEq]; positivity) (by rw [hBudgetCastEq, pow_succ]; nlinarith [hOneLeBPow k])
      _ = (k + 1) * s.logSizeBound n C₀ := by rw [Real.log_pow, Sc.logSizeBound]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSizeBound n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [hBudgetCastEq, hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hOneLeBPow k))]
  · rw [hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k]
namespace ParameterSet
variable {s : Sc} {n C₀ p : ℕ} (h : ParameterSet s n C₀ p)
include h
end ParameterSet
end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
