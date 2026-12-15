/- Reading edition
Uses the certificate depth estimate and a lower bound on the auxiliary length to bound the
elimination parameter plus one by a tower.
-/

import P.Arithmetic.C.CoordinateDualTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.E.TowerArith

private theorem twenty_le_auxiliary_length (q t : ℕ) (hq : 3 ≤ q) : 20 ≤ auxiliaryLength2 q t := by
  unfold auxiliaryLength2 auxiliaryLength
  calc (20 : ℕ) ≤ 6 * 1 * 4 * 1 := by norm_num
    _ ≤ 6 * (t + 1) * (q + 1) * (LocalCertificateExistence.rootAuxiliaryOffset q + 1) := by gcongr <;> omega

theorem elimination_degree_below : EliminationBoundImport := by
  intro d q t hq hm
  have hl : auxiliaryLength2 q t ≤ towerInput2 d q t := by unfold towerInput2; omega
  have hq' : q ≤ towerInput2 d q t := by unfold towerInput2; omega
  have hy : 20 ≤ towerInput2 d q t := (twenty_le_auxiliary_length q t hq).trans hl
  have n := @tower_bound_of_le_two_pow_twenty 0 (towerInput2 d q t) hy
  have L : ImportedBelow 0 (towerInput2 d q t) 0 (auxiliaryLength2 q t) := tower_bound_of_le_two_pow (hl.trans Nat.lt_two_pow_self.le)
  have Q : ImportedBelow 0 (towerInput2 d q t) 0 q := tower_bound_of_le_two_pow (hq'.trans Nat.lt_two_pow_self.le)
  have A : ImportedBelow 0 (towerInput2 d q t) 4 (LocalCertificateExistence.matrixAuxiliaryOffset q + 2) :=
    (((n 7).mul Q).add (n 39)).of_le2 (by unfold LocalCertificateExistence.matrixAuxiliaryOffset LocalCertificateExistence.firstPowerExponent LocalCertificateExistence.secondPowerExponent; omega)
  have M : ImportedBelow 0 (towerInput2 d q t) 6 (specializedCertificateDepth q t) := tower_bound_of_le_two_pow (by omega)
  have S : ImportedBelow 0 (towerInput2 d q t) 6 (2 ^ (2 * specializedCertificateDepth q t)) := Nat.pow_le_pow_right two_pos hm
  have T := (n 8).mul ((M.add (n 1)).pow 2)
  exact (((((n 2).mul (T.mul (L.add A))).add (n 1)).up.compare_rescaled_matrices S).of_le2
    (iterated_quadratic_step_add_one_le_pow (2 * specializedCertificateDepth q t) (2 * (8 * (specializedCertificateDepth q t + 1) ^ 2 * (auxiliaryLength2 q t + (LocalCertificateExistence.matrixAuxiliaryOffset q + 2)))))).mono
    (by decide)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
