/- Reading edition
Combines uniform prime selection with auxiliary size bounds and monotonicity to obtain the
binary form inequality with a three-level tower multiplier.
-/

import P.Arithmetic.P.PrimeSelectionTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.E.TowerArith ArithmeticCore.TowerConstants2

theorem selection_multiplier_le_tower_three (hD : CertificateDepthBound) (hK : EliminationBoundImport) (hS : InstanceSizeBelow) (hB : TowerInputBound)
    (hA : SelectionSizeFourthPowerBound) (hT : PrimeSelectionMultiplierBelow) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    primeSelectionMultiplier enlargeGrowth d q t ≤ StatementData.expTower 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) := by
  have h := hD d q t hq
  refine (hT d q t hq h (hA d q t hq h) (hS d q t hq h (hK d q t hq h))).trans (tower_mono10 3 ?_)
  have := hB d q t
  omega

theorem binary_form_tower_three_of_bounds (hD : CertificateDepthBound) (hK : EliminationBoundImport) (hS : InstanceSizeBelow) (hB : TowerInputBound) (hM : HeightMultiplierMonotonicity)
    (hF : BinaryFormOfPrimeSelection) (hA : SelectionSizeFourthPowerBound) (hT : PrimeSelectionMultiplierBelow) (hC : IsUniformBound PrimeSelectionBound enlargeGrowth) {q : ℕ}
    (hq : 3 ≤ q) (d t : ℕ) :
    squarefreeFormHeightBound d q (1 / (t + 1)) (StatementData.expTower 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (selection_multiplier_le_tower_three hD hK hS hB hA hT hq d t)) (hF _ hC d q t hq)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
