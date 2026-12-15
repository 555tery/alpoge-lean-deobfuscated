/- Reading edition
Bounds generic fiber degrees using centered norms and shows that most good primes avoid
all integers in a short interval starting at Q.
-/

import P.PrimeCoordinates.S.ShiftedStepInterpolationDefect
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.E.EventualScaleVarianceBoundsPart2
import P.PrimeCoordinates.I.IntegralNodeEvaluationEstimates

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.ArithmeticCore.Scales.eventually_generic_fiber_degree_le (hA : DegreeEstimates d C) (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧
        (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤
        s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.eval2 (intPairToRat (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm2 (E.eval2 (intPairToRat (Q, 1))).center2 *
          (∑ v, norm2 (E.z v).center2 - norm2 (E.eval2 (intPairToRat (Q, 1))).center2)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [ArithmeticCore.Scales.eventually_le_lambda (8 * C) (ArithmeticCore.Scales.eight_mul_le_T C),
    ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hC h1 k E R Q hQ hR hg
        hH hk hR'
  refine (generic_fiber_degree_le_of_translations hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ evaluationError C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold evaluationError
    positivity
  calc (k + 1) * evaluationError C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact evaluation_error_le_sixth_power hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.ArithmeticCore.Scales.eventually_not_dvd_of_exp_bound (C₁ : ℝ)
    [ArithmeticCore.Scales.Control (C₁ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
        Real.log Q ≤ C₁ * s.J →
    ForMostGoodPrimes (s.invLambdaPow 1) fun p : PowerOfTwoConstraints C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) :
        ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [ArithmeticCore.Scales.eventually_J_pow_nine_le_primeCount h₀,
    ArithmeticCore.Scales.eventually_le_J (2 * C₁ + 2) (ArithmeticCore.Scales.two_mul_add_two_le_T C₁),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))
        (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos] with s hn hC h2 ⟨ht, hLe3, hLamPowLeJ⟩ k Q hQ hk hLogBound28
  have hl : 0 < s.lam := by linarith
  have hOneLeJ : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, ForMostGoodPrimes (s.invLambdaPow 2) fun p : PowerOfTwoConstraints C₀ s.J =>
      ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine ForMostGoodPrimes.not_dvd_of_log_bound (by omega) ?_
    have hvLeJ : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hLamPowLeJ)
    have hvNonneg : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.invLambdaPow 2 * s.J ^ 9 := by
      rw [Sc.invLambdaPow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hOneLeJ (by norm_num)
    have h₃ : 0 ≤ s.invLambdaPow 2 := by unfold Sc.invLambdaPow; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.invLambdaPow 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (ForMostGoodPrimes.forall_fin one).mono ?_ fun _ h => h
  calc k * s.invLambdaPow 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.invLambdaPow; gcongr
    _ = s.invLambdaPow 1 := by unfold Sc.invLambdaPow; field_simp
include hA
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
