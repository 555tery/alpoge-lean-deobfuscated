/- Reading edition
Combines uniform prime selection and height conductor estimates to derive the natural
number abc inequality with triple tower argument 10⁶(n + 2).
-/

import P.Arithmetic.P.PrimeSelectionToHeightBounds
import P.Arithmetic.H.HeightBoundsToTowerInequalities
import P.Arithmetic.F.FrobeniusScaleAndRuleRealization
import P.Arithmetic.C.CoordinateApproximationTowerCutoff
import P.Arithmetic.C.ConcreteInstanceSpanningAndApprox
import P.Arithmetic.P.PowerSizeAmplificationEstimates
import P.Arithmetic.L.LiftedTowerEstimateAssembly

namespace ArithmeticCore.HasUniformCoordinateApproximation
open E PolynomialElimination

section
variable (hS : GridExtension gridBound) (hL : PreliminaryApproximation.primeCombinationLiftStatement)
include hS hL

theorem uniform_prime_selection_bound : TowerConstants2.IsUniformBound PrimeSelectionBound enlargeGrowth :=
  TowerConstants2.prime_selection_of_coordinate_vanishing _
      (ConstantTuple2.CoordinateVanishing.uniformApprox_of_scaleReduction
      ConstantTuple2.CoordinateVanishing.amplification_scale_bounds hS _ (scale_to_length_reduction (depthIndex hL)))

variable (hC : CertificateFamily LocalCertificateExistence.mul_integer_log_height_zero_le2
    LocalCertificateExistence.basePowerFourBound certificateSizeBound)
include hC

theorem height_conductor_bound_enlarged_growth (d t : ℕ) : StatementData.FieldInequalityAt d (1 / (t + 1))
    (stageHeightThreshold enlargeGrowth d t) :=
  prime_selection_to_height_reduction hC _ (uniform_prime_selection_bound hS hL) d t

theorem natural_inequality_million_tower (n : ℕ) : StatementData.AbcInequalityAt (1 / (n + 1))
    (StatementData.expTower 3 (10 ^ 6 * (n + 2)) : ℕ) := by
  have e : 5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 10 ^ 6 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := height_to_natural_inequality_reduction n _ _ (height_conductor_cutoff_bound 1 n)
      (height_conductor_bound_enlarged_growth hS hL hC 1 n)
  rwa [e] at h
end

end ArithmeticCore.HasUniformCoordinateApproximation
