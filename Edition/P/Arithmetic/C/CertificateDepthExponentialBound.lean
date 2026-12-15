/- Reading edition
Rewrites powers of four as powers of two to bound twice the certificate depth by two
raised to the combined input plus six.
-/

import P.Arithmetic.C.CoordinateDualTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual

private theorem twice_four_pow_sub_one_le_two_pow {k n : ℕ} (h : 2 * k ≤ n) :
    2 * (4 ^ k - 1) ≤ 2 ^ (n + 1) := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hle : 2 ^ (2 * k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  rw [pow_succ]
  omega

theorem certificate_depth_bound : CertificateDepthBound := by
  intro d q t _
  unfold specializedCertificateDepth towerInput2 Gadget.LocalCertificateExistence.certificateDepth Gadget.LocalCertificateExistence.firstPowerExponent
  calc 2 * (4 ^ ((auxiliaryLength2 q t + (q + 4) + 1) / 2) - 1)
      ≤ 2 ^ (auxiliaryLength2 q t + q + 5 + 1) := twice_four_pow_sub_one_le_two_pow (by omega)
    _ ≤ 2 ^ (d + q + auxiliaryLength2 q t + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
