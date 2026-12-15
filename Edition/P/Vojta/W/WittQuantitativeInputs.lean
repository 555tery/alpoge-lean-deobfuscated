/- Reading edition
Combines imported degree bounds for Witt coordinate polynomials and lifts with algebraic
dependence estimates to establish the quantitative Witt polynomial input statement.
-/

import P.Arithmetic.W.WittPullbacksAndClearedTaylorOperators
import P.Arithmetic.C.ChartWeightSeriesAndLowerTailBounds
import P.Arithmetic.R.RelationFiltrationsMirrorCopy
import P.Arithmetic.P.PowerDerivativeBoundsMirrorCopy
import P.Arithmetic.W.WittDenominatorClearingByExactWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import P.Arithmetic.T.TaylorOperatorWeightEstimatesMirror
import P.Arithmetic.W.WittRecursionAndStagedKernelBounds
import P.Arithmetic.C.ChartCountingAndFilteredTaylorEstimates
import P.Arithmetic.C.ChartUpperTailsAndWittSubstitution
import P.Arithmetic.W.WittInverseAndRelationWeightEstimates
import P.Arithmetic.C.ClearedWittTaylorVanishing

namespace ArithmeticCore.V

open ArithmeticCore.UniformSelection.IsSplitGadget in
theorem witt_polynomial_inputs_hold : ArithmeticCore.UniformSelection.WittPolynomialInputs.QuantitativeInputs :=
  assemble_quantitative_inputs (polynomial_map_of_taylor_properties truncated_inverse_identity
      inverse_numerator_weight_bounds dependence_bound witt_product_coeff_bound
      quotient_coeff_bound_of_weight_bounds
    taylor_vanishing_of_inverse_identity taylor_pullback_linearity taylor_value_at_one flat_approximation_weight_bound
        taylor_thickening_of_coeff_bounds) witt_coordinate_degree_bound
        wittLift_degree
    split_gadget_property_all_levels clear

end ArithmeticCore.V
