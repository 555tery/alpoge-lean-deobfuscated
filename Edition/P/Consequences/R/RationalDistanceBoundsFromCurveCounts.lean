/- Reading edition
Combines uniform curve counts and sextic square value bounds to obtain quantitative line
and circle concentration results for planar rational distance sets.
-/

module
public import P.Consequences.A.AssembledCorollaryInstances
public import P.Consequences.I.InversionRationalDistanceCircles
public import P.Consequences.H.HeightBudgetsForSymmetricExcess
public import P.Consequences.S.SymmetricExcessUnitBound
public import P.Consequences.B.BoundedSubgroupPolynomialSelection
public import P.Consequences.S.SharperCircleExceptionBound
public import P.Consequences.S.SexticSquareValuesViaPlaneCurves
public import P.Consequences.R.RegularDifferentialsOnSexticCurves
public import P.Consequences.S.SexticGenusFromTwoDifferentials
public import P.Consequences.H.HyperellipticFunctionFieldProperty

public section

namespace ArithmeticResults.HyperellipticHeights

open ArithmeticResults.QuadraticModelGenusFormula ArithmeticResults.Curves2 ArithmeticResults.RelativeHeightBounds ArithmeticCore.V.Vojta

theorem quadratic_auxiliary_bounds : ParameterizedExcessEstimate :=
  excess_estimate_of_selection_and_bound bounded_subgroup_decomposition_holds degree_mul_excess_le_of_bound

theorem sextic_bound_of_plane_curve_bound (G : ℕ → ℕ) (h : UniformAffineZeroCountBound G) : SexticGenusTwoPointBound (G 7) :=
  sextic_square_value_reduction exists_function_field_point
    (sextic_genus_of_regular_differentials IntegralBasisCharts.exists_two_chart_integral_basis lattice_basis_properties
        hyperelliptic_function_field_property
      sextic_differentials_regular) G h

theorem RationalDistanceStructureAt.sharp_concentration {N B : ℕ} (h : RationalDistanceStructureAt N)
    (hB : SexticGenusTwoPointBound B) : lineOrCircleExceptionBound (N + (B + 8) + 4) :=
  sharp_concentration_of_circle_bound N (B + 8) h (cospherical_bound_of_line_bound (B + 1)
    (collinear_bound_of_normalized_bound B (rational_distance_bound_of_sextic_bound B hB)))

theorem exists_sharp_concentration_bound (hP : VojtaTypeInequality sharpError) (hH : UniformHyperellipticBound)
    (hU : DegreeUniformPlaceBound) : ∃ N, lineOrCircleExceptionBound N := by
  obtain ⟨N, hN⟩ := (integral_and_thue_corollaries hP hH hU).1
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  exact ⟨_, RationalDistanceStructureAt.sharp_concentration (N := N) hN
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq⟩

theorem plane_bounds_of_growth {G : ℕ → ℕ} (hG : Monotone G) (hF : BoundedDegreeDenseHeightBound G)
    (hD : UniformPointCountBound G) (hP : UniformAffineZeroCountBound G) :
    RationalDistanceStructureAt (countingBoundFromGrowth G) ∧ GeneralPositionBoundAt (countingBoundFromGrowth G + 7) :=
  pipeline_hypotheses_hold.plane_bounds_of_growth quadratic_auxiliary_bounds sextic_bound_of_plane_curve_bound hG hF hD hP

theorem plane_bounds_of_lift {G G' : ℕ → ℕ} (hL : Lift G G') (hF : BoundedDegreeDenseHeightBound G)
    (hD : UniformPointCountBound G) (hP : UniformAffineZeroCountBound G) :
    ConjugateSquareBounds.RationalDistanceStructureAt (G' 0) ∧ ConjugateSquareBounds.GeneralPositionBoundAt (G' 0) :=
  pipeline_hypotheses_hold.plane_bounds_of_lift quadratic_auxiliary_bounds sextic_bound_of_plane_curve_bound hL hF hD hP

theorem quantitative_conjugate_square_bounds : ConjugateSquareBounds.QuantitativeIntegralAndThueBounds :=
  pipeline_hypotheses_hold.quantitative_bounds_of_pipeline quadratic_auxiliary_bounds sextic_bound_of_plane_curve_bound

theorem sharp_concentration {G G' : ℕ → ℕ} (hL : Lift G G') (hF : BoundedDegreeDenseHeightBound G)
    (hD : UniformPointCountBound G) (hP : UniformAffineZeroCountBound G) : lineOrCircleExceptionBound (G' 0) := by
  have key := (plane_bounds_of_growth hL.1.1 hF hD hP).1.sharp_concentration (sextic_bound_of_plane_curve_bound G hP)
  have h₁ := count_le_iterate_ninety hL.1
  have h₂ := (hL.1.up (hL.1.val_add_le h₁ h₁) (by norm_num)).trans (hL.2 0)
  have h₃ : G 7 + 2 ≤ countingBoundFromGrowth G := by
    rw [countingBoundFromGrowth, shiftedCountingBound]
    omega
  intro S hS hlt
  exact key S hS (lt_of_le_of_lt (by exact_mod_cast (by omega)) hlt)

end ArithmeticResults.HyperellipticHeights
