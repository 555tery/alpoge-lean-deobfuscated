/- Reading edition
Proves that increasing the height multiplier preserves the binary form inequality by
establishing nonnegativity of the discriminant and coefficient size contribution.
-/

import P.Arithmetic.C.CoordinateDualTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget

namespace HeightMultiplierMonotonicity

private theorem logDisc_add_nonneg_of_logHouse_le (F : Type) [Field F] [NumberField F] (x : NumberField.RingOfIntegers F) (B : ℝ)
    (hB : ArithmeticCore.HeightElimination.logHouse x ≤ B) : 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + B := by
  have h1 := ArithmeticCore.HeightElimination.one_le_lD2 F
  have h2 : 0 ≤ ArithmeticCore.HeightElimination.logHouse x := by
    unfold ArithmeticCore.HeightElimination.logHouse
    exact Real.log_nonneg (le_max_left _ _)
  linarith

end HeightMultiplierMonotonicity

theorem height_multiplier_mono : HeightMultiplierMonotonicity := by
  intro d q δ A A' hA hF F _ _ hd G hG hsq B hB a b hb h0 hh
  apply hF F hd G hG hsq B hB a b hb h0
  exact le_trans (mul_le_mul_of_nonneg_right hA (HeightMultiplierMonotonicity.logDisc_add_nonneg_of_logHouse_le F (G.coeff 0) B (hB 0))) hh

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
