/- Reading edition
Bounds the fourth power of the prime selection size using the explicit auxiliary length
formula and an exponential estimate for a cubic polynomial.
-/

import P.Arithmetic.P.PrimeSelectionTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget

namespace SelectionSizeFourthPowerBound

theorem cubic_le_two_pow2 {y : ℕ} (hy : 20 ≤ y) : (y ^ 2 + 10) * (y + 1) + 1 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h3 : 20 * n ^ 2 ≤ n ^ 3 := by
      have := Nat.mul_le_mul_right (n ^ 2) hn
      nlinarith [this]
    rw [h2]
    nlinarith [ih, hn, h3]

theorem auxiliary_length_eq (q t : ℕ) : auxiliaryLength2 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [auxiliaryLength2, auxiliaryLength, LocalCertificateExistence.rootAuxiliaryOffset, LocalCertificateExistence.matrixAuxiliaryOffset, LocalCertificateExistence.firstPowerExponent, LocalCertificateExistence.secondPowerExponent]
  ring

theorem tower_input_lower_bounds (d : ℕ) {q : ℕ} (t : ℕ) (hq : 3 ≤ q) :
    exponentR2 q t ≤ towerInput2 d q t ∧ 20 ≤ towerInput2 d q t := by
  have hl := auxiliary_length_eq q t
  have h1 : 6 * q * (t + 1) ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
    nlinarith [Nat.zero_le t, Nat.zero_le q]
  have h2 : 6 * 1 * 4 * 62 ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
  simp only [exponentR2, towerInput2, hl]
  omega

end SelectionSizeFourthPowerBound

theorem selection_size_fourth_power_bound : SelectionSizeFourthPowerBound := by
  intro d q t hq hm
  obtain ⟨hr, hy⟩ := SelectionSizeFourthPowerBound.tower_input_lower_bounds d t hq
  set y := towerInput2 d q t with hyDef2
  have hd : d ≤ y := by simp only [hyDef2, towerInput2]; omega
  have hm' : specializedCertificateDepth q t ≤ 2 ^ (y + 5) := by
    rw [pow_succ] at hm
    omega
  have hApply3 := SelectionSizeFourthPowerBound.cubic_le_two_pow2 hy
  have hsq : exponentR2 q t ^ 2 + 10 ≤ y ^ 2 + 10 := by
    have := Nat.pow_le_pow_left hr 2
    omega
  have hProdBound : (exponentR2 q t ^ 2 + 10) * (d + 1) ≤ (y ^ 2 + 10) * (y + 1) :=
    Nat.mul_le_mul hsq (by omega)
  have hKey6 : dualDegreeBound d q t ≤ 2 ^ (y + 6) := by
    have h5 : 2 ^ (y + 5) = 2 ^ y * 32 := by rw [pow_add]; norm_num
    have h6 : 2 ^ (y + 6) = 2 ^ y * 64 := by rw [pow_add]; norm_num
    simp only [dualDegreeBound]
    omega
  calc dualDegreeBound d q t ^ 4 ≤ (2 ^ (y + 6)) ^ 4 := Nat.pow_le_pow_left hKey6 4
    _ = 2 ^ (4 * y + 24) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (4 * y + 40) := Nat.pow_le_pow_right (by norm_num) (by omega)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
