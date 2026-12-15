/- Reading edition
For field degree d and absolute discriminant D, bounds the original threshold by
2^(2^(252500·2^d + 8)) · (2 + ⌊log₂ D⌋)^120. A prime above this larger threshold also
clears the original one.
-/

import P.Arithmetic.N.NonIntegralRationalFullImage

namespace ArithmeticCore.EllipticCurves.SimplifiedThreshold

open ArithmeticResults

def serreUniformityThreshold (d D : ℕ) : ℕ := 2 ^ 2 ^ (252500 * 2 ^ d + 8) * (2 + Nat.log 2 D) ^ 120

theorem polynomial_sum_le_power_product {T K c d A L : ℕ} (hT : T ≤ A) (hK : K ≤ A) (hc : c ≤ A) (hd : 120 * d + 1 ≤ A)
    (hA : 202 ≤ A) (hL : 1 ≤ L) :
    T + 120 * d + 1 + K + c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 256 * L ^ 120 := by
  have hAL : A ≤ A * L := Nat.le_mul_of_pos_right _ hL
  have h1 : 2 * (d + 100 * A * L) ≤ A ^ 2 * L := by
    have : 202 * (A * L) ≤ A * (A * L) := Nat.mul_le_mul_right _ hA
    calc 2 * (d + 100 * A * L) = 2 * d + 200 * (A * L) := by ring
      _ ≤ A * (A * L) := by omega
      _ = A ^ 2 * L := by ring
  have h2 : c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 241 * L ^ 120 :=
    calc _ ≤ A * (A ^ 2 * L) ^ 120 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 _)
      _ = A ^ 241 * L ^ 120 := by ring
  have h3 : A ≤ A ^ 241 * L ^ 120 :=
    (Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
  have h4 : 4 * (A ^ 241 * L ^ 120) ≤ A ^ 15 * (A ^ 241 * L ^ 120) :=
    Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) A))
  calc _ ≤ 4 * (A ^ 241 * L ^ 120) := by omega
    _ ≤ A ^ 15 * (A ^ 241 * L ^ 120) := h4
    _ = A ^ 256 * L ^ 120 := by ring

def doubleExp (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem double_exp_mono {m n : ℕ} (h : m ≤ n) : doubleExp m ≤ doubleExp n :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem constant_eq_double_exp : exceptionalPrimeThreshold = doubleExp 2170 := rfl

theorem auxiliary_bound_le_double_exp_log {c d D E : ℕ} (hK : (c * 2 ^ 120 * (42 * 120) ^ (21 * 120)) ^ 2 ≤ doubleExp 17)
    (hc : c ≤ doubleExp 17) (hE : 2170 ≤ E) (hd : 120 * d + 1 ≤ E) :
    fullImageThreshold c 120 d (doubleExp E) D ≤ doubleExp (E + 8) * (2 + Nat.log 2 D) ^ 120 := by
  have hNumericalBound := double_exp_mono (show 17 ≤ E by omega)
  have hExpMul : E ≤ doubleExp E := (Nat.lt_two_pow_self (n := E)).le.trans Nat.lt_two_pow_self.le
  have hAuxBound : doubleExp (E + 8) = doubleExp E ^ 256 := by
    unfold doubleExp
    rw [pow_add 2 E 8, pow_mul]
    norm_num
  rw [hAuxBound]
  exact polynomial_sum_le_power_product (constant_eq_double_exp.le.trans (double_exp_mono hE)) (hK.trans hNumericalBound) (hc.trans hNumericalBound)
    (hd.trans hExpMul) (le_trans (le_trans (by norm_num) hE) hExpMul) (le_trans one_le_two (Nat.le_add_right _ _))

theorem bound_le_simplified_bound (d D : ℕ) : bound d D ≤ serreUniformityThreshold d D := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  have hA : abcConstant d 99 = doubleExp (252500 * 2 ^ d) :=
    congrArg doubleExp (by ring : 2500 * 2 ^ d * (99 + 2) = 252500 * 2 ^ d)
  unfold bound
  rw [hA]
  exact auxiliary_bound_le_double_exp_log (by decide +kernel) (by decide +kernel) (by omega) (by omega)

theorem uniformity_with_simplified_bound : NumberFieldFullImageBound serreUniformityThreshold := fun F _ _ W p hΔ hNonCMByLattice hp hB hD =>
  full_image_uniform_bound F W p hΔ hNonCMByLattice hp ((bound_le_simplified_bound _ _).trans_lt hB) hD

end ArithmeticCore.EllipticCurves.SimplifiedThreshold
