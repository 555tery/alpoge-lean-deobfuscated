/- Reading edition
Combines a rule system threshold estimate with uniform selection and cutoff bounds to
derive explicit height–conductor and natural number inequalities.
-/

import P.Arithmetic.T.TowerBoundReductionStatements
import P.Arithmetic.I.InfiniteDepthScalingConclusion
import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants

namespace ArithmeticCore.TowerConstants2

theorem rule_system_threshold_bound : lengthBoundHolds E.InfiniteDepthScaling.ruleSystemThreshold :=
  fun _ _ hT hτ hι hn => E.InfiniteDepthScaling.rule_system_estimate_of_threshold E.InfiniteDepthScaling.slope_one_ingredients hT hτ hι hn

section
variable (hL : lengthToSelectionReduction) (hH : PrimeSelectionOfCoordinateVanishing) (hF : PrimeSelectionToHeightReduction) (hT : CutoffBound)
include hL hH hF

theorem uniformBound_primeSelection : IsUniformBound PrimeSelectionBound enlargeGrowth := hH _ (hL _ rule_system_threshold_bound)

theorem height_conductor_bound_abc_constant (d t : ℕ) : StatementData.FieldInequalityAt d (1 / (t + 1)) (abcVariantConstant d t) :=
  hF _ (uniformBound_primeSelection hL hH hF) d t

include hT

theorem height_conductor_bound_and_tower (d t : ℕ) : StatementData.FieldInequalityAt d (1 / (t + 1)) (abcVariantConstant d t) ∧
    abcVariantConstant d t < StatementData.expTower 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  ⟨height_conductor_bound_abc_constant hL hH hF d t, (hT d t).trans_le (E.TowerArith.tower_mono10 3 (Nat.sub_le _ _))⟩

theorem natural_inequality_tower_of_reduction (hN : HeightToNaturalInequalityReduction) (n : ℕ) :
    StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) := by
  have e : 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 2 * 10 ^ 5 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := hN n _ _ (hT 1 n) (height_conductor_bound_abc_constant hL hH hF 1 n)
  rwa [e] at h

end

end ArithmeticCore.TowerConstants2
