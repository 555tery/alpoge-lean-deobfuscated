/- Reading edition
Supplies grid and certificate results to derive both the triple tower abc inequality and
double tower height bound under the remaining preliminary hypothesis.
-/

import P.Arithmetic.P.PrimeSelectionToMillionTowerAbc
import P.Elimination.W.WittGridExtensionAndCertificateFamily
import P.AdditionalResults.M.MillionScaleAbcAndHeightBounds

namespace ArithmeticCore.HasUniformCoordinateApproximation
open E PolynomialElimination

theorem height_conductor_of_preliminary (hL : PreliminaryApproximation.primeCombinationLiftStatement) (d t : ℕ) :
    StatementData.FieldInequalityAt d (1 / (t + 1)) (stageHeightThreshold enlargeGrowth d t) :=
  height_conductor_bound_enlarged_growth extend_from_bounded_grid hL parameter_elimination_certificates d t

theorem million_tower_abc_of_preliminary (hL : PreliminaryApproximation.primeCombinationLiftStatement) (n : ℕ) :
    StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 3 (10 ^ 6 * (n + 2)) : ℕ) :=
  natural_inequality_million_tower extend_from_bounded_grid hL parameter_elimination_certificates n

theorem explicit_bounds_of_preliminary (hL : PreliminaryApproximation.primeCombinationLiftStatement) : StatementData.AbcTripleTowerMillion ∧ StatementData.HeightDoubleTowerHalfMillion :=
  ⟨million_tower_abc_of_preliminary hL, fun d t F _ _ hF x h0 h1 => (height_conductor_of_preliminary hL d t F hF x h0 h1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((height_conductor_cutoff_bound d t).le.trans
      (E.TowerArith.tower_mono10 2 (Nat.sub_le _ 1)))) (zero_le_one.trans (HeightElimination.one_le_lD2 F))))⟩

end ArithmeticCore.HasUniformCoordinateApproximation
