/- Reading edition
Combines auxiliary Witt polynomial existence over residue closures with a Witt family
construction hypothesis to derive the auxiliary tower implication for frame heights.
-/

module
public import P.Vojta.L.LocalizedModelRealization
public import P.Vojta.W.WittFrameHomogenization
public import P.Vojta.T.TowerPeriodRepresentation
public import P.Vojta.F.FinitenessOfBoundedTowerData
public import P.Vojta.S.SelectedPlacePositiveLogBound
public import P.Vojta.F.FinitePlaceNormPowerFormula
public import P.Vojta.F.FinitePlaceResiduePrimeBounds
public import P.Vojta.R.RamifiedUniformizerConstruction
public import P.Vojta.L.LocalTowerNormalization
public import P.Vojta.N.NaturalCastAndInverseHeights
public import P.Vojta.A.AuxiliaryPlaceSumReduction
public import P.Vojta.T.TowerWittPolynomialReduction
public import P.Vojta.B.BoundedRelationsFromTowerPlaceSums
public import P.Vojta.F.FrameHeightCriterionReduction

@[expose] public section

namespace ArithmeticCore.V.AuxiliaryTower

theorem transfer_step_of_auxiliary_polynomial (witt_auxiliary_poly_exists_of_prime : ∀ (p : ℕ) [Fact p.Prime],
    ArithmeticCore.UniformSelection.Approximation3.ChartTreeReductionBound p
    (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p))
    (family : WittConstruction.FamilyEliminationBounds) : ModelReductionStep :=
  frame_height_of_auxiliary_inputs witt_auxiliary_poly_exists_of_prime family model_realization frame_construction
      exists_tower_period_representation bounded_tower_data_finite selected_place_height_bound finite_place_norm_power
    finite_place_residue_characteristic_bounds local_tower_normalization nat_cast_and_inverse_height_bound
        ramified_uniformizer_reduction auxiliary_place_sum_reduction tower_witt_polynomial_reduction
        bounded_relation_from_tower_inputs frame_height_criterion_reduction

end ArithmeticCore.V.AuxiliaryTower
