/- Reading edition
Combines the established cutoff and reduction estimates to obtain a third-level tower
height–conductor bound and a fourth-level tower natural number inequality.
-/

import P.Arithmetic.H.HeightConductorTowerBoundAssembly
import P.Arithmetic.L.LiftedTowerEstimateAssembly
import P.Arithmetic.H.HeightConductorFromUniformSelection
import P.Arithmetic.H.HeightToNaturalInequalityTowerReduction
import P.Arithmetic.S.ScaledLogSizeAndTowerGrowth
import P.Arithmetic.R.RuleSystemThresholdTowerEstimates
import P.Arithmetic.A.AmplifiedLengthToSelectionReduction

namespace ArithmeticCore.TowerConstants2
open StatementData

theorem abcVariantConstant_spec (d t : ℕ) : FieldInequalityAt d (1 / (t + 1)) (abcVariantConstant d t) ∧
    abcVariantConstant d t < expTower 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  height_conductor_bound_and_tower ConstantTuple2.Sized2.length_to_selection_reduction
      prime_selection_of_coordinate_vanishing primeSelectionToHeightReduction_holds
      (cutoffBound_of_scaledLogSizeBounds scaled_log_size_bounds) d t

theorem heightConductorBound_tower (d t : ℕ) : FieldInequalityAt d (1 / (t + 1)) (expTower 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ) :=
  fun F _ _ hF x h0 h1 => ((abcVariantConstant_spec d t).1 F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (abcVariantConstant_spec d t).2.le) (zero_le_one.trans (HeightElimination.one_le_lD2 F))))

theorem naturalInequality_tower (n : ℕ) : AbcInequalityAt (1 / (n + 1)) (expTower 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) :=
  natural_inequality_tower_of_reduction ConstantTuple2.Sized2.length_to_selection_reduction
      prime_selection_of_coordinate_vanishing primeSelectionToHeightReduction_holds
      (cutoffBound_of_scaledLogSizeBounds scaled_log_size_bounds) height_to_natural_inequality_reduction n

end ArithmeticCore.TowerConstants2
