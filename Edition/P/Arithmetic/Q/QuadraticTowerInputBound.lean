/- Reading edition
Expands the auxiliary length and bounds its quadratic factor to show that the combined
input plus 300 is at most d + 50(q + 6)²(t + 2).
-/

import P.Arithmetic.C.CoordinateDualTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget

namespace TowerInputBound

theorem auxiliaryLength_eq (q t : ℕ) : auxiliaryLength2 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [auxiliaryLength2, auxiliaryLength, LocalCertificateExistence.rootAuxiliaryOffset, LocalCertificateExistence.matrixAuxiliaryOffset, LocalCertificateExistence.firstPowerExponent, LocalCertificateExistence.secondPowerExponent]
  ring

theorem length_factor_le_quadratic (q : ℕ) : 6 * (q + 1) * (7 * q + 41) ≤ 50 * (q + 6) ^ 2 := by
  nlinarith [Nat.zero_le q]

end TowerInputBound

theorem tower_input_bound : TowerInputBound := by
  intro d q t
  have h1 := TowerInputBound.length_factor_le_quadratic q
  have h2 : (t + 1) * (6 * (q + 1) * (7 * q + 41)) ≤ (t + 1) * (50 * (q + 6) ^ 2) :=
    Nat.mul_le_mul_left _ h1
  have h3 : q + 300 ≤ 50 * (q + 6) ^ 2 := by nlinarith [Nat.zero_le q]
  rw [towerInput2, TowerInputBound.auxiliaryLength_eq]
  nlinarith [h2, h3]

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
