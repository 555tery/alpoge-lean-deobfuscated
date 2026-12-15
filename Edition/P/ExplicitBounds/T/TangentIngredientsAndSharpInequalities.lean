/- Reading edition
Assuming the growth, tangent, polynomial and terminal estimates, derives number-field
height bounds for ε = 1/(n + 1), including the explicit triple-exponential version.
-/

import P.ExplicitBounds.P.ProjectiveLevelAndSharpBoundAssembly
import P.ExplicitBounds.E.ExplicitTripleTowerHeightBound
import P.ExplicitBounds.L.LeadingMinorPivotElimination
import P.ExplicitBounds.S.SimpleRootPowerSeriesLifting
import P.ExplicitBounds.C.CharpolyIntegralElimination
import P.ExplicitBounds.S.SimpleRootStateRescaling
import P.ExplicitBounds.C.CharacteristicCoefficientHeightEstimate
import P.ExplicitBounds.F.FirstOrderTangentRelation
import P.ExplicitBounds.E.ExtendedTangentSystemConstruction
import P.ExplicitBounds.T.TangentHeightStepEstimates
import P.ExplicitBounds.G.GenericSystemTowerArithmetic

namespace ArithBounds.ProjectiveEstimates.ImportedChain
open ProjectiveEstimates.LevelBounds ProjectiveEstimates.OrderedLevels

theorem tangent_ingredients : ReductionSteps where
  integer := integer_relation_of_rational_relation
  hAlgebraic13 := tangentHeightBound_holds
  simple := exists_simple_root_state
  hTriangle4 := exists_power_series_root_of_simple
  relation := integral_elimination
  height := log_height_eval_charpoly_coeffs
  mono := determinantValuationBound_mono
  hJacobian2 := liftingImplication_holds
  initialHypothesis := lift_bounded_system
  step := tangent_height_step
  hLevel10 := sharpInequalityReduction_holds
  bound := sharp_threshold_le_triple_tower

theorem sharp_inequalities_of_imported_chain (additionLawsExistIff : GrowthProperties) (gate : ∀ a,
    tangentSystemHeightRelation a (importedProjectiveLevelBound a 8))
    (symbols : LevelPolynomials)
    (hLevel10 : Construction6.SumProductStateReduction2 Construction6.SumProductStateReduction2.stateReductionBound) (zero :
        Construction6.TerminalStateHeightBound Construction6.sumProductHeightFactor) :
    (∀ d n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1)) (LevelBounds.sharp_inequality_all_degrees d n)) ∧
        StatementData.explicitTowerBound :=
  sharpInequality_and_main_of_steps tangent_ingredients additionLawsExistIff gate symbols hLevel10 zero
      Construction6.sum_product_state_and_relation_mono

end ArithBounds.ProjectiveEstimates.ImportedChain
