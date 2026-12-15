/- Reading edition
Supplies established auxiliary results to the combined bound assembly, leaving two
hypotheses about lifted growth functions.
-/

module

public import P.Arithmetic.T.TwoVarietyBoundAssembly
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.S.SpecializationWithCommonDenominator
public import P.Vojta.S.SpecialisedHeightBoundsFromQuotients
public import P.Vojta.M.MatrixDescentAndDiscriminantEstimates
public import P.Vojta.A.AdjoiningQuotientsToTangentSystems
public import P.Vojta.F.FrameSelectionAndHeightControl
public import P.Vojta.B.BoundaryExceptionHomogenization
public import P.Vojta.N.NormalizedChartsAndShiftedRatios
public import P.Vojta.U.UniformBoundsFromCompatibleLeads
public import P.Vojta.E.EliminationFromSystemHeightBounds
public import P.Vojta.A.AugmentedCoordinateHeightAndLocalMinors
public import P.Vojta.H.HomogenizationAndRadicalBounds
public import P.Vojta.H.HomogeneousRelationsFromBoxEstimates
public import P.Vojta.M.MapHeightsFromHomogeneousRelations
public import P.Vojta.H.HomogeneousBoundsFromElimination
public import P.Vojta.S.SpecializedLogJacobianBounds
public import P.Vojta.P.PeriodChartDeterminantReduction
public import P.Vojta.S.SpecialisedPolynomialHeightBounds
public import P.Vojta.L.LogJacobianBasisTransfer

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitBoundsAndTwoVarietyInputs
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.V.Vojta.Field

theorem height_bounds_of_quotient_and_tangent (hFirstEstimate6 : QuotientHeightBoundOfLift) (hSecondEstimate4 :
    TangentBoundsOfLift) : HeightBoundsOfTangentException :=
  sum_product_inputs_assembly growth_closure_properties_hold hFirstEstimate6 hSecondEstimate4
      specialization_of_bounded_quotients independence_of_quotient_bounds tangent_bound_of_local_estimates
      quotient_jacobian_of_tangent_bound
    frame_height_bound_of_lift system_exceptional_of_boundary system_height_of_frame_bounds
        uniform_bounds_of_compatible_leads elimination_of_system_height tuple_height_of_quotient_jacobian
        primitive_sum_bound_of_tuple_height
    homogeneous_relations_of_box_bounds map_height_of_homogeneous_relations homogeneous_bound_of_elimination
        specialised_frame_bound_of_estimates period_cover_of_box_estimates specialised_height_of_frame_bounds
        period_height_of_dual_basis_bound

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitBoundsAndTwoVarietyInputs
