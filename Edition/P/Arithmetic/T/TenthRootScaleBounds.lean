/- Reading edition
Extracts a tenth root bound from a power inequality and derives scale estimates under the
assumption that Q is at least 100.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling

theorem le_rpow_tenth_of_pow_ten_le {x J : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ J) : x ≤ J ^ (1 / 10 : ℝ) := by
  calc x = (x ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = J ^ (1 / 10 : ℝ) := by norm_num

theorem sizeParameter_holds : SizeParameterReduction := by
  intro _ A d n S b C J t Q h
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast h.Q_lower_bound
  have hOneLeQ : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hOneLeQ (by norm_num)
  have hFourThousandLeT : (4000 : ℝ) ≤ t := by linarith [h.t_lower_bound, hsq, h2]
  have hOneLeT : (1 : ℝ) ≤ t := by linarith
  have hTNonneg : (0 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.hundred_le_lam.twenty_le_b
  have hOneLeTPow : (1 : ℝ) ≤ t ^ b := one_le_pow₀ hOneLeT
  have hTPowLeLam : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have hLamLeTPowSucc : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    linarith
  have hp : (t ^ (b + 30)) ^ 10 ≤ J := by
    rw [← pow_mul, Nat.mul_comm]; exact h.hundred_le_lam.t_pow_le_j
  have hx : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := le_rpow_tenth_of_pow_ten_le (by positivity) hp
  have hJPos : (0 : ℝ) < J := by linarith [h.hundred_le_lam.powerBound3]
  refine ⟨hFourThousandLeT, (pow_le_pow_right₀ hOneLeT hb).trans hTPowLeLam, ?_, hx, ?_⟩
  · have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := mul_le_mul_of_nonneg_right hLamLeTPowSucc (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  · have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log hJPos).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.hundred_le_lam.hLogLe46
    rw [Real.exp_neg]
    exact inv_anti₀ hJPos hle

end ArithmeticCore.E.InfiniteDepthScaling
