/- Reading edition
Combines depth, degree, instance size and multiplier bounds to obtain a nine-level tower
estimate and transfers the binary form inequality by monotonicity.
-/

import P.Arithmetic.C.CoordinateDualTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.E.TowerArith

theorem imported_multiplier_le_tower_nine (hD : CertificateDepthBound) (hK : EliminationBoundImport) (hS : InstanceSizeBelow) (hT : HeightMultiplierBelow)
    (hB : TowerInputBound) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    importedHeightMultiplier d q t ≤ StatementData.expTower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) := by
  have h := hD d q t hq
  exact (hT d q t hq (hS d q t hq h (hK d q t hq h))).trans (tower_mono10 9 (hB d q t))

theorem binary_form_tower_nine_of_bounds (hD : CertificateDepthBound) (hK : EliminationBoundImport) (hS : InstanceSizeBelow) (hT : HeightMultiplierBelow)
    (hB : TowerInputBound) (hM : HeightMultiplierMonotonicity) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ)
    (hF : squarefreeFormHeightBound d q (1 / (t + 1)) (importedHeightMultiplier d q t)) :
    squarefreeFormHeightBound d q (1 / (t + 1)) (StatementData.expTower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (imported_multiplier_le_tower_nine hD hK hS hT hB hq d t)) hF

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
