/- Reading edition
Combines system height estimates and normalization reductions with prime selection and an
all-degrees transfer hypothesis to establish the weighted height statement.
-/

module
public import P.Vojta.A.AssembledLogJacobianBounds
public import P.Vojta.T.TowerHeightBoundAssembly
public import P.Vojta.U.UniformBoundsByFiniteSystemReindexing
public import P.Vojta.B.BlockScalingAndNormalization
public import P.Vojta.E.EulerIdentityForMissingBlocks
public import P.Vojta.M.ModelsFromMinimalPrimes
public import P.Vojta.G.GenericModelSpecializationByDenominators
public import P.Vojta.S.SmallPolynomialsAndSpecializationCover
public import P.Vojta.L.LeadingSystemHeightEstimate
public import P.Vojta.P.PlaceSpecializationRelation
public import P.Vojta.T.TupleHeightFromNormalizedBlocks
public import P.Vojta.N.NormalizedBoundsFromFrameEstimates

@[expose] public section

namespace ArithmeticCore.V.CenteredGaussianCombinations

theorem weighted_bounds_of_prime_and_transfer (hBase47 : PrimeSelectionBoundExists) (gate : TransferAllDegreesGate) : HeightFunctions.CenteredGaussianCombinations :=
  of_system_height_estimates hBase47 LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.log_jacobian_point_bound gate SmallHeight.towerHeightBound_holds uniform_bounds_of_system_bounds uniform_bounds_of_normalized_bounds coordinate_zero_of_missing_block
    finite_generic_realizations2 exit specialization_cover_from_models_holds leading_system_bound_holds frame_bound_from_log_jacobian_holds tuple_height_le_sum_block_heights normalized_bounds_of_frame_estimates

end ArithmeticCore.V.CenteredGaussianCombinations
