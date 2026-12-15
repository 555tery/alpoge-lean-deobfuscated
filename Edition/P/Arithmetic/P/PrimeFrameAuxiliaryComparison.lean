/- Reading edition
Derives an auxiliary comparison for prime frame data using the fact that the distinguished
prime exceeds one.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory

theorem primeSelection_holds : PrimeSelectionReduction2 := by
  intro _ A d T K a Q' y e hK hQ hV
  have hq : (1 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.one_lt
  have hQCastPos : (0 : ℝ) < ((a.q : ℕ) : ℝ) := one_pos.trans hq
  have hLogQPos : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos hq
  have hJNonneg : 0 ≤ K.J := hK.j_pos.le
  have hQR : (K.Q : ℝ) ^ 12 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hJDivQLe : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left hJNonneg (hK.prime_pow_real_pos 12) hQR
  have hQPrimePos : (0 : ℝ) < (Q' : ℝ) := (hK.prime_pow_real_pos 12).trans_le hQR
  have hAbsCastLeExp : ∀ x : ℤ, |(x : ℝ)| ≤ Real.exp (ArithmeticCore.integerLogHeight x) := by
    intro x
    unfold ArithmeticCore.integerLogHeight
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hy : ∀ v l, |(y v l : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l
    have h2 := (hV.adm v l).2
    have h3 : ArithmeticCore.integerLogHeight (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by
      have h4 : ArithmeticCore.integerLogHeight (y v l) - e v l * Real.log ((a.q : ℕ) : ℝ) ≤ K.J / (Q' : ℝ) := by
        rw [le_div_iff₀ hQPrimePos]
        linarith
      linarith
    calc |(y v l : ℝ)| ≤ Real.exp (ArithmeticCore.integerLogHeight (y v l)) := hAbsCastLeExp _
      _ ≤ Real.exp (e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h3
      _ = ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hQCastPos]
  have he : ∀ v l, e v l ≤ a.SubmodulesInCoordinateSpan l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.hMax2 l).1
    have hk : 0 ≤ (1 : ℝ) / (T.k : ℝ) := by positivity
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.SubmodulesInCoordinateSpan l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 hLogQPos
  refine ⟨he, fun v l => ?_, ?_, fun v hV2 => ?_⟩
  ·
    show |((rescaledVector (a.q : ℕ) a.SubmodulesInCoordinateSpan y e v l : ℤ) : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
    simp only [rescaledVector]
    push_cast
    calc |(y v l : ℝ) * ((a.q : ℕ) : ℝ) ^ (a.SubmodulesInCoordinateSpan l - e v l)|
        = |(y v l : ℝ)| * ((a.q : ℕ) : ℝ) ^ (a.SubmodulesInCoordinateSpan l - e v l) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hQCastPos.le _)]
      _ ≤ (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) * ((a.q : ℕ) : ℝ) ^ (a.SubmodulesInCoordinateSpan l - e v l) :=
          mul_le_mul_of_nonneg_right (hy v l) (pow_nonneg hQCastPos.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  ·
    funext l
    simp [rescaledVector, hV.zero]
  ·
    have hs : e v = 0 := hV.small v hV2
    refine ⟨y v, fun l => ?_, ?_⟩
    · simpa [hs] using hy v l
    · funext l
      simp [rescaledVector, hs]

end ArithmeticCore.E.InfiniteDepthScaling
