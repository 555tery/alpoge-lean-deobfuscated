/- Reading edition
Assembles the collected ingredient lemmas and the germ bound to derive the period
specialization bound, the sharp Lang–Vojta type bound and the degree adjusted height
bound.
-/

import P.Arithmetic.B.BombieriLangFromProjectiveBound
import P.Arithmetic.A.AssembledIngredientsAndGermBoundPart2
import P.Arithmetic.B.BoundedAlgebraicElementCounting
import P.Arithmetic.V.ValuationPivotForDerivations
import P.Arithmetic.C.ChangeOfTranscendenceBasisProof
import P.Arithmetic.E.EffectiveMonicRelationProof
import P.Arithmetic.I.IntegralityTransferProof
import P.Arithmetic.T.TrailingCoeffCriterionProof
import P.Arithmetic.V.ValuationJacobianBoundProof
import P.Arithmetic.C.CriterionToClosureProof
import P.Arithmetic.T.TranscendentalStepLogDerivatives
import P.Arithmetic.T.TriangularModelConstruction
import P.Arithmetic.P.PoleClearingStepProof
import P.Arithmetic.P.PlacewiseRegularityBoundProof
import P.Arithmetic.U.UnitPowerHeightStep
import P.Arithmetic.L.LocalUnitHeightEstimate
import P.Arithmetic.L.LocalFormBoundStepProof
import P.Arithmetic.B.BasisSizeBoundProof
import P.Arithmetic.S.SpecializedDivisorialStep
import P.Arithmetic.I.IndependentSpecializationStep
import P.Arithmetic.L.LiftedPairHeightBoundsProof
import P.Arithmetic.L.LiftedLangVojtaBoundsProof
import P.Arithmetic.S.SpecializationHeightDichotomy
import P.Arithmetic.N.NestedGrowthMonicBounds
import P.Arithmetic.S.SizedElementClosurePart2
import P.Arithmetic.G.GrowthFunctionComparisons
import P.Arithmetic.I.IteratedGrowthTowerBound
import P.Arithmetic.C.CutoffReductionTowerBounds
import P.Arithmetic.S.SpecialisationValuationRing
import P.Arithmetic.L.LocalGermAssembly
import P.Arithmetic.E.ExplicitPeriodBoundSimplification
import P.Arithmetic.T.TangentMinorDerivedBounds

namespace ArithmeticCore.EffectiveTranscendence
open ArithmeticCore.V

theorem slope_one_ingredients : AuxiliaryParameterEstimates :=
  ⟨bounded_algebraic_element_count, valuation_pivot_exists, change_of_transcendence_basis, bounded_generator_step,
      integrality_transfer, small_derivative_criterion,
    valuation_jacobian_bound, criterion_to_closure_step2, transcendental_step_extension2, triangular_model_construction,
        pole_clearing_step,
    placewise_regularity_bound, unit_power_height_step, local_log_jacobian_bound, local_form_bound_step, basis_size_bound,
    specialized_divisorial_step, independent_specialization_step, lifted_pair_height_bounds2,
        lifted_independent_form_height_bound, specialization_height_dichotomy2, nested_growth_assembly,
    sized_element_closure, growth_satisfies_hypotheses, iterate_tower_bound, cutoff_reduction2, specialisation_point_exists,
    germ_assembly, explicit_period_bounds, tangent_minor_derived_bounds⟩

theorem main_period_specialization_bound : MainPeriodSpecializationBound :=
    (explicit_bounds arithmetic_proof_inputs slope_one_ingredients germ_logJacobian_place_sum_bound).1

theorem main_sharp_lang_vojta : MainSharpLangVojta :=
    (explicit_bounds arithmetic_proof_inputs slope_one_ingredients germ_logJacobian_place_sum_bound).2.1

theorem main_degree_adjusted_bound : MainDegreeAdjustedBound :=
    (explicit_bounds arithmetic_proof_inputs slope_one_ingredients germ_logJacobian_place_sum_bound).2.2

end ArithmeticCore.EffectiveTranscendence
