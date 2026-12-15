/- Reading edition
Defines computable curve and plane height parameters and derives nonvanishing and
effective height estimates from the slope hypothesis.
-/

import P.NumberFields.T.TowerBoundsForExplicitAbcConstants
import P.NumberFields.E.ExplicitCurveAndPlaneHeightBounds
import P.Arithmetic.C.ConditionalPlaneHeightConclusion
import P.Arithmetic.M.MainBoundsComputability
import P.NumberFields.C.ComputableBoundConstants
import P.NumberFields.C.ComputabilityOfFactorialHeightBound
import P.NumberFields.A.AckermannBoundForVojtaEstimates

namespace ArithmeticCore.NumberFields.Bounded2
open ExplicitAbc NumberField E.TowerArith
open StatementData (expTower)

def vanishingBoundParameter (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (4 * k + 160)
def curveHeightParameter : ℕ → ℕ → ℕ := explicitMainBound vanishingBoundParameter
def planePointHeightParameter : ℕ → ℕ := planeHeightParameter curveHeightParameter

open CoordDual.FactorialPointBoundComputable in
theorem height_parameters_computable : (Computable fun q : ℕ × ℕ => curveHeightParameter q.1 q.2) ∧ Computable planePointHeightParameter :=
  have h : Computable vanishingBoundParameter := computable_pow6 (.const 2) (computable_pow6 (.const 2) (computable_pow6 (.const 2)
    (computable_add6 (computable_mul8 (.const 4) computable_id) (.const 160))))
  ⟨computable_explicit_main_bound h, computable_planeHeightParameter h⟩

variable (slope : LatticeRealizationOfStageHypotheses)
include slope

theorem nonzero_vanishing_bound_of_slope : nonzeroVanishingBound vanishingBoundParameter := by
  intro F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hIndexJ
  have one : k ≤ 2 ^ (k + 20) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hundred_le_lam : 36 * (k + 20) + 460 ≤ 2 ^ (4 * k + 160) := by
    have := Nat.lt_two_pow_self (n := 4 * k)
    rw [pow_add]
    omega
  have factor : nonzeroVanishingCoefficient n k k ≤ vanishingBoundParameter k := HasUniformCoordinateApproximation.below_absorb_offset
    (projective_constant_growth (by omega) hn (hnk.trans one) one (HasUniformCoordinateApproximation.imported_below_of_le_two_pow_of_le one (by omega))) hundred_le_lam
  have exponent : projectiveExponent n ≤ vanishingBoundParameter k :=
    HasUniformCoordinateApproximation.imported_below_of_le_two_pow_of_le (y := 2 ^ (4 * k + 160)) (projective_exponent_le_pow hn (hnk.trans one)) (by omega)
  refine Constants2.ExplicitInequalities2.PrimeSelectionGrowthOfVanishing.nonzero_witt_vanishing_mono (projective_estimate_of_slope slope hn hnk F ι κ s k J hι hκ hs le_rfl ?_) factor
  exact (((imported_projective_level_bound_properties _ F).2.1 _ _ factor).trans ((height_recursion_properties F).2.2.2.1 _ _ exponent)).trans hIndexJ

theorem uniform_curve_height_of_slope : uniformCurveHeightBound curveHeightParameter :=
  uniform_curve_height_of_vanishing (nonzero_vanishing_bound_of_slope slope)

open PlaneModel2 in
theorem plane_point_height_of_slope : planePointHeightBound planePointHeightParameter :=
  plane_point_height_of_vanishing (nonzero_vanishing_bound_of_slope slope) ramified_place_uniformizer_representation
    (adapted_generator_reduction finite_place_bounds_and_integrality local_derivative_estimate (pole_clearing_from_local_derivative local_derivative_estimate) ramified_place_uniformizer_representation numerator6) bounded_integral_generator_equation
    exists_shift_large_norm_denominator planeModelNormBound_holds

theorem ackermann_height_bounds_of_slope : Constants2.ExplicitInequalities2.EffectiveHeightBounds2 fun g => ack 12 (g + 5) :=
  (ExtendedVars.Arithmetic7.explicit_bound_of_growth (nonzero_vanishing_bound_of_slope slope)).mono (imported_vojta_bound_le_ack fun j => by
    have h : 4 * j + 160 ≤ 2 ^ (j + 180) := by
      have := Nat.lt_two_pow_self (n := j)
      rw [pow_add]
      omega
    exact tower_mono10 3 (h.trans (Nat.pow_le_pow_right two_pos (le_tower 4 _))))

theorem uniform_pair_estimate_of_slope : polylogSpecializationBound := (ExtendedVars.Arithmetic7.uniform_pair_estimate (nonzero_vanishing_bound_of_slope slope)).1

end ArithmeticCore.NumberFields.Bounded2
