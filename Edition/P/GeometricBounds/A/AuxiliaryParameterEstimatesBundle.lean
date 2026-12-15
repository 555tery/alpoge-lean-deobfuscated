/- Reading edition
Bundles the separately proved derivation, valuation, and descent lemmas into the full
collection of auxiliary parameter estimates.
-/

import P.GeometricBounds.Q.QuantitativeInputsAssembly
import P.GeometricBounds.L.LogJacobianBoundsAtCoordinatePlaces
import P.GeometricBounds.P.PolynomialDerivationsAndResidueIndependence
import P.GeometricBounds.U.UniformizerLogJacobianBound
import P.GeometricBounds.P.PowerLiftUnitBound
import P.GeometricBounds.G.GoodDiscriminantExistence
import P.GeometricBounds.B.BottomFieldIntegralityTransfer
import P.GeometricBounds.T.TraceDualBasisIntegralSpan
import P.GeometricBounds.F.FormSpaceSpanExistence
import P.GeometricBounds.B.BoundedLogJacobianWitnessConstruction
import P.GeometricBounds.B.BoundedDivisorialLiftDerivation
import P.GeometricBounds.L.LinearRelationCutout
import P.GeometricBounds.N.NonDivisorialSeparationProof
import P.GeometricBounds.U.UnitHeightStepProof
import P.GeometricBounds.I.IteratedLogJacobianAscent
import P.GeometricBounds.F.ForwardStepDerivation
import P.GeometricBounds.B.BoundedApproximationDescent
import P.GeometricBounds.A.AuxiliaryFormExistence
import P.GeometricBounds.B.BoundaryPolynomialHeightInequality
import P.GeometricBounds.G.GenericFrameLiftAndDescent
import P.GeometricBounds.P.PairwiseDifferenceHeightNormalization
import P.GeometricBounds.N.NumberFieldHeightBoundAssembly
import P.GeometricBounds.N.NormalizedHeightBoundDerivation

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

theorem slope_one_ingredients : AuxiliaryParameterEstimates :=
  ⟨derive_log_jac_bounds_at_coord_places, derive_residue_independent_subset, derive_uniformizer_log_jac_bound,
      derive_power_lift_unit_bound, derive_good_discriminant_exists, bounded_denominator_reduction,
    bounded_integral_span_of_generator, derive_form_space_span_exists, derive_bounded_divisorial_witness,
        derive_bounded_divisorial_lift, derive_linear_relation_cutout, derive_non_divisorial_separation,
        unit_height_step2,
    approx_unit_bound_of_iterated_step, derive_forward_step, bounded_witness_of_span_reduction,
        derive_auxiliary_form_exists, derive_truncated_height_bounds, tower_height_bound5,
    normalize_tuple_with_height_bound, height_bound_of_generic_descent, derive_normalized_height_bound⟩

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
