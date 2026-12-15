/- Reading edition
Rearranges a scaled linear logarithmic inequality into a cleaner bound, and converts a
logarithmic upper bound on r·log a into the power bound aʳ ≤ N·Hᴺ·|m|.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2
theorem scaled_log_inequality_rearrange {r r' : ℕ} {L u₀ secondVolume v₀ v₁ v₂ lm hNe3 : ℝ} (hr' : 1 ≤ r')
    (hrPrimeLower : 2 * r * v₁ ≤ r')
    (hv₂ : 0 ≤ v₂) (hlm : 0 ≤ lm) (hlH : 0 ≤ hNe3)
    (h : r' * L ≤ 2 * r' * (u₀ + secondVolume * hNe3) + 2 * (v₀ + v₁ * lm + v₂ * hNe3)) :
    r * L ≤ 2 * r * (u₀ + |v₀|) + lm + 2 * r * (secondVolume + v₂) * hNe3 := by
  have hRPrimeSign : (1 : ℝ) ≤ r' := by exact_mod_cast hr'
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : (r : ℝ) * (r' * L) ≤ r * (2 * r' * (u₀ + secondVolume * hNe3) + 2 * (v₀ + v₁ * lm + v₂ * hNe3)) :=
    mul_le_mul_of_nonneg_left h hr0
  have h2 : (r : ℝ) * v₀ ≤ r' * r * |v₀| := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self v₀) hr0, mul_nonneg hr0 (abs_nonneg v₀)]
  have h3 : 2 * r * v₁ * lm ≤ r' * lm := mul_le_mul_of_nonneg_right hrPrimeLower hlm
  have h4 : (r : ℝ) * v₂ * hNe3 ≤ r' * r * v₂ * hNe3 := by
    nlinarith [mul_nonneg (mul_nonneg hr0 hv₂) hlH]
  have key : (r' : ℝ) * (r * L) ≤ r' * (2 * r * (u₀ + |v₀|) + lm + 2 * r * (secondVolume + v₂) * hNe3) := by
    nlinarith
  exact le_of_mul_le_mul_left key (by linarith)

theorem pow_le_of_log_bound {a m : ℤ} {H r N : ℕ} (ha : 1 ≤ a) (hm : m ≠ 0) (hH : 1 ≤ H) {γ β : ℝ}
    (hGammaAux2 : Real.exp γ ≤ N) (hPowMem7 : β ≤ N) (h : r * Real.log a ≤ γ + Real.log |(m : ℝ)| + β * Real.log H) :
    a ^ r ≤ N * H ^ N * |m| := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show (0 : ℤ) < a by omega)
  have hm' : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
  have hHReal : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hLogHLe : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  have e1 : (a : ℝ) ^ r = Real.exp (r * Real.log a) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos ha' r)]
  have e2 : (H : ℝ) ^ N = Real.exp (N * Real.log H) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hHReal N)]
  have step : (a : ℝ) ^ r ≤ N * (H : ℝ) ^ N * |(m : ℝ)| := by
    rw [e1, e2]
    calc Real.exp (r * Real.log a) ≤ Real.exp (γ + Real.log |(m : ℝ)| + N * Real.log H) :=
          Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hPowMem7 hLogHLe])
      _ = Real.exp γ * |(m : ℝ)| * Real.exp (N * Real.log H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hm']
      _ ≤ N * |(m : ℝ)| * Real.exp (N * Real.log H) := by gcongr
      _ = N * Real.exp (N * Real.log H) * |(m : ℝ)| := by ring
  have hcast : ((a ^ r : ℤ) : ℝ) ≤ ((N * H ^ N * |m| : ℤ) : ℝ) := by
    push_cast
    exact step
  exact_mod_cast hcast
end ArithmeticResults.Integral
