/- Reading edition
Combines degree bounds for Witt coordinates and lifts with algebraic dependence inputs to
establish the quantitative Witt polynomial inputs, and derives the lattice core statement
from imported components.
-/

import P.Arithmetic.P.PolynomialMapModuloStabilizerAssembly
import P.Arithmetic.A.AuxiliaryPolynomialAssembly
import P.Arithmetic.R.RelationFiltrationsOnJetPolynomials
import P.Arithmetic.P.PowerDerivativeBoundsViaFrobenius
import P.Arithmetic.I.InjectiveWittCoordinateReindexing
import P.Arithmetic.W.WittGeometricInverseAndHomogenization
import P.Arithmetic.L.LatticeApproximationByCharacterSums
import P.Arithmetic.L.LatticeIndependenceFromDualEstimate
import P.Arithmetic.T.TaylorOperatorWeightEstimates
import P.Arithmetic.S.SlopedWittFiltrationAndCarryBounds
import P.Arithmetic.F.FilteredPolynomialTaylorRemainders
import P.Arithmetic.W.WittVanishingAndSuccessorCoefficients
import P.Arithmetic.C.ChartCoefficientFiltration
import P.Arithmetic.F.FilteredImplicitWittExpansion
import P.Arithmetic.C.ChartExchangeCoefficientBounds
import P.Arithmetic.C.ChartVariableNormalization
import P.Arithmetic.W.WeightedWittPowerSubstitution
import P.Arithmetic.C.ChartWeightSeriesNormalization
import P.Arithmetic.C.ChartRowWeightUpperTail
import P.Arithmetic.C.ChartRowWeightLowerTail
import P.Arithmetic.C.ChartWindowCountingFromTailBounds
import P.Arithmetic.S.StagedCommonKernelDimension
import P.Arithmetic.C.ChartTreeEvaluationIdentity
import P.Arithmetic.A.AuxiliaryPolynomialConstraintAssembly
import P.Arithmetic.T.TruncatedInverseIdentityProof
import P.Arithmetic.I.InverseNumeratorWeightBounds
import P.Arithmetic.W.WittPolynomialEvaluationWeightBounds
import P.Arithmetic.W.WittProductCoefficientFiltrations
import P.Arithmetic.Q.QuotientCoefficientBoundProof
import P.Arithmetic.T.TaylorVanishingFromInverseIdentity

namespace ArithmeticCore.V

open ArithmeticCore.UniformSelection.IsSplitGadget in
theorem witt_polynomial_inputs_hold : ArithmeticCore.UniformSelection.SplitGadget.QuantitativeInputs :=
  assemble_quantitative_inputs (polynomial_map_of_taylor_properties truncated_inverse_identity inverse_numerator_weight_bounds algebraic_dependence_degree witt_product_coeff_bound quotient_coeff_bound_of_weight_bounds
    taylor_vanishing_of_inverse_identity taylor_pullback_linearity taylor_value_at_one flat_approximation_weight_bound taylor_thickening_of_coeff_bounds) witt_coordinate_degree_bound wittLift_degree
    split_gadget_property_all_levels clear

open ArithmeticCore.UniformSelection.Assembly4 in
theorem lattice_core_holds : ArithmeticCore.UniformSelection.Core.latticeIndependence := box_lattice_existence lattice_point_exists

open ArithmeticCore.UniformSelection.AuxVar in
theorem auxiliaryPolynomials_holds : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AuxiliaryPolynomials p K :=
  fun p _ K _ _ => auxiliary_polynomials_of_components p K (sloped_witt_filtration_properties p) filtered_taylor_estimate (witt_coeff_formula_of_taylor_estimate p) (chartFiltration p K)
    (implicit_expansion_of_filtration p K) (chart_bounds_of_polynomial_filtration p K) (chart_normalization_properties p K) (chartPolynomial p K) (chart_weight_normalization p)
    (chart_weight_upper_tail_bound p) (chart_weight_lower_tail_bound2 p) (window_counting_of_tail_bounds p) (staged_common_kernel_exists K) (chart_tree_evaluation_identity p K)
    (auxiliary_polynomials_of_inputs p K)

end ArithmeticCore.V
