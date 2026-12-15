/- Reading edition
Combines specialization height estimates, open locus transfer, generic derivation frames,
small relations, and fiber exclusion to establish the tower height bound.
-/

module
public import P.Vojta.G.GeneratedFieldSpecializationHeights
public import P.Vojta.N.NormalizedTupleCoordinateHeight
public import P.Vojta.P.PlaceLogSumHeightMajorant
public import P.Vojta.G.GlobalComparisonOfPlaceLogSums
public import P.Vojta.O.OpenLocusPointLifting
public import P.Vojta.O.OpenLocusAlgebraicityTransfer
public import P.Vojta.A.AlgebraicDependenceViaMatroidClosure
public import P.Vojta.G.GenericDerivationFrameConstruction
public import P.Vojta.S.SmallRelationsFromTransferCertificates
public import P.Vojta.P.PrimeFiberExclusionFromSmallRelations
public import P.Vojta.F.FiberExclusionByDimensionInduction
public import P.Vojta.L.LogJacobianHeightFromFiberExclusion

@[expose] public section

namespace ArithmeticCore.V.SmallHeight

theorem towerHeightBound_holds : TowerHeightBound :=
  tower_height_bound generated_field_height_bound coordinate_log_height_le_tuple place_log_sum_le_sum_heights
      place_log_sum_comparison open_locus_point_lifting open_locus_algebraicity_transfer
    algebraic_dependence_transfer generic_frame_of_dual_derivations small_relation_of_transfer
        prime_exclusion_of_small_relation fiber_exclusion_induction jacobian_height_of_fiber_exclusion

end ArithmeticCore.V.SmallHeight
