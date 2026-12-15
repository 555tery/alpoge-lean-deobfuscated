/- Reading edition
Uses q + 1 ≤ 2^q to prove both exponential inequalities required by the explicit auxiliary
growth parameters.
-/

module
public import P.Arithmetic.A.AuxiliaryGrowthBoundSpecificationsPart2

@[expose] public section

namespace ArithmeticCore.Gadget.LocalCertificateExistence

namespace AuxiliaryPowerBounds

theorem succ_le_two_pow2 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end AuxiliaryPowerBounds

theorem auxiliary_power_bounds2 : AuxiliaryPowerBounds := by
  intro q
  have h := AuxiliaryPowerBounds.succ_le_two_pow2 q
  unfold firstPowerExponent secondPowerExponent
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end ArithmeticCore.Gadget.LocalCertificateExistence
