/- Reading edition
Packages tangent ingredients from arithmetic model gates and power-series root estimates
and combines growth properties, level-eight height relations, level polynomials, and
descent bounds to deduce explicit quantitative inequalities.
-/

import P.Arithmetic.A.ArithmeticHeightBoundAssemblyPart2
import P.Arithmetic.E.ExplicitTowerHeightBounds
import P.Arithmetic.L.LeadingMinorColumnExchange
import P.Arithmetic.D.DescentStateBoundMonotonicity
import P.Arithmetic.P.PowerSeriesSimpleRootLifting
import P.Arithmetic.B.BoundedMonicElimination
import P.Arithmetic.S.SimpleRootEquationRescaling
import P.Arithmetic.C.CharacteristicCoefficientHeight
import P.Arithmetic.P.PowerSeriesTangentRelationsPart2
import P.Arithmetic.E.ExtendedTangentSystem
import P.Arithmetic.Q.QuantitativeTangentDescentStep
import P.Arithmetic.C.CoefficientParametrizedTowerBound

namespace ArithmeticCore.ExtendedVars.PrimeDefects.ImportedChain
open ArithmeticCore.One ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.PolyNorms

theorem tangent_ingredients : ArithmeticStepInputs where
  integer := translation_bound_of_small_aux_polynomial
  lim_mem := tower_exponent_reduction
  simple := sum_product_state_bounds
  polynomial_action := power_series_simple_root_lifting
  relation := exists_bounded_monic_relation4
  height := height_bound_eval_quotient_charpoly_coeff
  mono := transfer_ray_agreement
  hJacobian2 := tangent_relation
  jacobianMatrix := exists_bounded_tangent_extension
  step := main_result_of_auxiliary_bounds
  sectionFamily_exists := tower_height_bound2
  bound := scaled_power_bound

theorem sharp_inequality_and_explicit_tower_bound (additionLawsExistIff : GrowthIterationProperties) (gate : ∀ a, TangentHeightAuxiliaryBound a (importedProjectiveLevelBound a 8)) (symbols : InvariantTangentHeightBound)
    (sectionFamily_exists : BoundedRelationDescent QuantitativeMatrixDescent.relationHeightExponent) (zero : HeightGrowthStatement heightExponent) :
    (∀ d n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1)) (sharpInequalityBound d n)) ∧ StatementData.explicitTowerBound :=
  explicit_bounds tangent_ingredients additionLawsExistIff gate symbols sectionFamily_exists zero sumProductMonotone

end ArithmeticCore.ExtendedVars.PrimeDefects.ImportedChain
