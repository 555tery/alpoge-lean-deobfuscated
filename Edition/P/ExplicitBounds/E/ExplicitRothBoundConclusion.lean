/- Reading edition
Combines the binary parameter construction and approximation reductions with a computable
exponential vanishing bound to establish sequential, computable, and general Roth-type
bounds.
-/

import P.ExplicitBounds.B.BinaryGrowthAndRothBoundAssembly
import P.ExplicitBounds.G.GoodReductionViaResultants
import P.ExplicitBounds.B.BinaryWittFactorizationAtFiniteDepth
import P.ExplicitBounds.S.SeparatedWittFactorIdealEstimates
import P.ExplicitBounds.A.ApproximationIdealFiltrationAndDerivatives
import P.ExplicitBounds.B.BinaryWittPolynomialElimination
import P.ExplicitBounds.B.BoundedDegreeCombinationsInTwoVariables
import P.ExplicitBounds.B.BinaryRelationSpaceMembership
import P.ExplicitBounds.I.IntegerWittProductNonvanishing
import P.ExplicitBounds.B.BinaryAuxiliaryConstructionAssembly
import P.ExplicitBounds.L.LatticePointCountingForAuxiliary
import P.ExplicitBounds.A.AdmissibleBinaryParameterConstruction
import P.ExplicitBounds.P.PrimeSelectionToBalancedGrowth
import P.ExplicitBounds.R.ReductionToNormalizedCoprimeInputs
import P.ExplicitBounds.C.ComputabilityOfRothParameters
import P.ExplicitBounds.B.BinaryGrowthToRothApproximation
import P.ExplicitBounds.E.ExplicitSelectionBound

namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues

theorem simple_binary_parameters_exist : RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissibleChernoff :=
  simple_roth_bound_of_components binary_parameters_of_simple_kappa aux_existence_counting_holds
      binary_auxiliary_of_component_bounds good_reduction_holds
    binary_witt_factorization_at_depth separated_factors_product_ideal_bound derivative_loss_holds binary_witt_homogeneous_elimination
    monomial_power_combination_holds binary_relation_product_membership eval_product_frobenius_power_ne_zero

theorem roth_seq_of_uniform_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) :
    RothTypeApproximationWithConstant (rothConstantFromChernoff (polynomialRothConstantFromSelection
    B)) :=
  roth_bound_seq_of_vanishing hB simple_binary_parameters_exist prime_selection_to_binary_growth balanced_to_general_growth
    binary_growth_to_approximation

theorem roth_computable_of_uniform_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (modelInst :
    Computable B) : ComputableRothTypeApproximation :=
  computable_roth_bound_of_vanishing hB modelInst final_bounds_computable simple_binary_parameters_exist prime_selection_to_binary_growth
    balanced_to_general_growth binary_growth_to_approximation

theorem roth_seq_exponential_bound : RothTypeApproximationWithConstant (rothConstantFromChernoff
    (polynomialRothConstantFromSelection selectionBound)) :=
  roth_seq_of_uniform_vanishing uniformIntegerVanishing_selectionBound

theorem roth_computable_bound : ComputableRothTypeApproximation :=
  roth_computable_of_uniform_vanishing uniformIntegerVanishing_selectionBound selectionBound_primrec.to_comp

theorem roth_type_bound : EffectiveRothTypeApproximation := roth_bound_of_bound_seq roth_seq_exponential_bound

end ArithBounds.RothTheorem2
