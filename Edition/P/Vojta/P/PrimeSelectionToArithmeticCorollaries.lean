/- Reading edition
Combines prime selection and transfer certificates with height estimates to derive
conditional pair height bounds, generalized abc, unbounded specialization conductors, and
hypersurface non-density.
-/

import P.Vojta.P.PeriodRepresentationReductionChain
import P.Arithmetic.E.ExistenceOfRuleSystemGradeExposure
import P.Arithmetic.I.IntegerVanishingReductionCompletion
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly
import P.Vojta.P.PrimeSelectionBoundReduction
import P.Vojta.A.AssembledLogJacobianBounds
import P.Vojta.T.TowerHeightBoundAssembly
import P.Vojta.H.HeightToPairAndSharpBoundSteps
import P.Vojta.C.CombinedChartAndConductorConsequences
import P.Vojta.F.FieldTransferFromDifferentialInputs
import P.Vojta.U.UnramifiedPeriodReductionAssembly
import P.Vojta.A.AlgebraicRelationHeightBounds
import P.Vojta.G.GeneralizedAbcFromPairHeights

namespace ArithmeticCore.V
open StatementData

theorem exists_prime_selection_bounds : PrimeSelectionBoundExists := PrimeSelectionBound.prime_selection_bound_of_reduction hRule ConstantTuple2.integer_vanishing_reduction number_field_vanishing_reduction

variable (independence : TrivialCaseReduction) (model : ModelReductionStep)
include independence model

theorem transfer_certificate_univ : TransferCertificate Set.univ := transfer_gate_of_reduction_steps independence PeriodRepresentation.period_representation_bounds model Derivations2.field_transfer_of_differential_inputs exists_prime_selection_bounds

theorem uniform_model_pair_height : UniformModelPairHeightConjecture :=
  uniform_result_of_ingredients exists_prime_selection_bounds LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.log_jacobian_point_bound (fun _ => transfer_certificate_univ independence model) SmallHeight.towerHeightBound_holds
    importedCharts.height_to_pair_bound_step

theorem pair_height : PairHeightConjecture := pair_height_of_uniform_pair_height (uniform_model_pair_height independence model)

theorem unbounded_specialization_conductor : UnboundedSpecializationConductor := conductor_of_pair_height (pair_height independence model)

theorem generalized_abc : GeneralizedAbcConjecture := generalized_abc_of_pair_height (pair_height independence model)

theorem hypersurface_non_density : HypersurfaceNonDensity := importedCharts.conductor_consequence (unbounded_specialization_conductor independence model)

end ArithmeticCore.V
