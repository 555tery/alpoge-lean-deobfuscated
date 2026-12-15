/- Reading edition
Combines auxiliary estimates and lifts to establish uniform prime selection, then derives
numerical consequences and a height-conductor statement under an explicit tower
comparison.
-/

import P.PrimeSelection.H.HeightConductorParameterBudgetsPart2
import P.PrimeSelection.R.RuleLiftFromScaleAndFrobeniusDataPart2
import P.PrimeSelection.I.IntermediateScaleAndCutoffBoundsPart3
import P.PrimeSelection.S.ShiftedRuleCountingReductionPart2
import P.Arithmetic.U.UniformCoordinateVanishingFromLengths
import P.PrimeSelection.E.ExplicitPowerOfTwoBoundsPart2
import P.PolynomialCriteria.C.CoordinateVanishingToPrimeSelection
import P.Elimination.W.WittGridExtensionAndCertificateFamily
import P.AuxiliaryPolynomials.A.AuxiliaryPolynomialAssembly
import P.AdditionalResults.E.ExplicitAbcAndHeightTowerBounds

namespace ArithmeticCore.PrimeBounds

variable (hBaseProperty : AuxiliaryEstimate auxiliaryHeight) (lifts : E.PrimeLifting.PrimeCombinationFrameLifts)
include hBaseProperty lifts

theorem uniform_prime_selection_bound : AbcCriteria.IsUniformBound PrimeSelectionBound (enlargeGrowth explicitGrowth) :=
  assemble_uniform_bound PolynomialElimination.extend_from_bounded_grid @hBaseProperty apply_rule_with_height
      lengthToSelectionReduction_holds AbcCriteria.prime_selection_of_coordinate_vanishing
    (rule_of_scale_and_sizes choose_scale (realize_sizes_of_lifts @lifts))

theorem combine_abc_estimates
    (deriveLogBound : ∀ B, AbcCriteria.IsUniformBound PrimeSelectionBound B → ∀ j, 2 ≤ j →
        AbcCriteria.LogRadicalLowerBoundAboveCutoff j (AbcCriteria.cutoffAt B j))
    (size : AbcCriteria.SizeBound) (nat : AbcCriteria.NaturalInequalityReduction) (h : AbcCriteria.LogGapReduction) :
    StatementData.RationalAbcInequality ∧ StatementData.AbcLogarithmicGap :=
  have above := deriveLogBound _ (uniform_prime_selection_bound @hBaseProperty @lifts)
  ⟨naturalInequality_tower2 above (cutoff_of_height size height_bound) nat, fun a b c ha hb hab e hc hl => by
    simpa using log_gap_12_78 above (cutoff_of_height size height_bound) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem number_field_abc_of_coefficient_bound (hCoefficientBound : HeightConductorCoefficientBound) :
    StatementData.NumberFieldAbcDoubleTower := fun d t F _ _ hF x h0 h1 =>
  (height_conductor_of_uniform_bound (AuxiliaryPolynomials.certificate_family_of_elimination PolynomialElimination.elim)
      (uniform_prime_selection_bound @hBaseProperty @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hCoefficientBound d t))
      (zero_le_one.trans (HeightElimination.one_le_lD2 F))))

end ArithmeticCore.PrimeBounds
