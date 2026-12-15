/- Reading edition
Computes the auxiliary order at t + 1 explicitly and proves the required growth bound of 2
raised to 8192 times t + 2.
-/

import P.Arithmetic.B.BinaryPeriodBoundsToSlopeOne

noncomputable section
namespace ArithmeticCore.Flat.One
open ArithmeticCore.Gadget ArithmeticCore.Gadget.LocalCertificateExistence

namespace DiscriminantCoefficientBound

theorem order_succ_eq_two_pow (t : ℕ) : order (t + 1) = 2 ^ (1488 * (t + 2) + 8) := by
  have hl : certificateLevel (t + 1) = 1488 * (t + 2) := by
    simp only [certificateLevel, auxiliaryLength, rootAuxiliaryOffset, matrixAuxiliaryOffset, firstPowerExponent, secondPowerExponent]
    ring
  have hk : (certificateLevel (t + 1) + firstPowerExponent 3 + 1) / 2 = 744 * (t + 2) + 4 := by
    rw [hl]
    simp only [firstPowerExponent]
    omega
  have h4 : (4 : ℕ) ^ (744 * (t + 2) + 4) = 2 ^ (1488 * (t + 2) + 8) := by
    rw [show 1488 * (t + 2) + 8 = 2 * (744 * (t + 2) + 4) by ring, pow_mul]
    norm_num
  unfold order certificateDepth
  rw [hk, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), h4]

end DiscriminantCoefficientBound

open SlopeOneReduction DiscriminantCoefficientBound in
theorem auxiliary_growth_le_two_pow : DiscriminantCoefficientBound := by
  intro t
  have hr : 18 * (t + 2) ≤ 2 ^ (t + 7) := by
    have h : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
    have e : 2 ^ (t + 7) = 2 ^ (t + 2) * 32 := by
      rw [show t + 7 = (t + 2) + 5 by ring, pow_add]
      norm_num
    omega
  have hR5 : (18 * (t + 2)) ^ 2 ≤ 2 ^ (1488 * (t + 2) + 8) := by
    calc (18 * (t + 2)) ^ 2 ≤ (2 ^ (t + 7)) ^ 2 := Nat.pow_le_pow_left hr 2
      _ = 2 ^ (2 * t + 14) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (1488 * (t + 2) + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold discriminantCoefficient ratio_const_of_sq_eq
  rw [exponent_r_succ_eq, order_succ_eq_two_pow]
  set o := 2 ^ (1488 * (t + 2) + 8) with ho
  have hsum : (18 * (t + 2)) ^ 2 + o ≤ 2 * o := by omega
  obtain ⟨K, hErrBound4, hK⟩ : ∃ K, o = 2 ^ K ∧ K = 1488 * (t + 2) + 8 := ⟨_, ho, rfl⟩
  calc 40 * o ^ 3 * (18 * (t + 2) * ((18 * (t + 2)) ^ 2 + o))
      ≤ 2 ^ 6 * o ^ 3 * (2 ^ (t + 7) * (2 * o)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul hr hsum)
    _ = 2 ^ (4 * K + t + 14) := by rw [hErrBound4]; ring
    _ ≤ 2 ^ (2 ^ 13 * (t + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

end ArithmeticCore.Flat.One
