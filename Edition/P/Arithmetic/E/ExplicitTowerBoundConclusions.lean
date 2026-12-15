/- Reading edition
Assembles the auxiliary parameter estimates and deduces the explicit tower-type
statements, including a Lang-type bound with tower error, from the computable seven-jump
bounds.
-/

import P.Arithmetic.M.MainBoundsFromIngredientsPart2
import P.Arithmetic.P.ParameterEstimatesMainReduction
import P.Arithmetic.F.FrameMatrixEstimate
import P.Arithmetic.H.HeightComparisonInput
import P.Arithmetic.V.ValuationMatrixPlaceEstimates
import P.Arithmetic.T.TowerParameterArithmetic
import P.Arithmetic.I.InequalityConsequencesByMonotonicity
import P.Arithmetic.F.FinalTwoVarietyReduction

namespace ArithmeticCore.ExplicitTowerBounds
open ArithmeticCore.Complete2.IdealSheafHeightBounds

theorem slope_one_ingredients : AuxiliaryParameterEstimates :=
  ⟨EffectiveTranscendence.slope_one_ingredients, frame_matrix_estimate, height_comparison_proof,
      valuation_matrix_bounds2, tower_parameter_bounds,
    inequality_consequences, final_reduction⟩

theorem explicit_atlas_place_bound : ExplicitAtlasPlaceBound := (explicit_bounds slope_one_ingredients).1

theorem tower_bound_statement_holds : SharpIdealAtlasInequality uniformTowerBound := (explicit_bounds slope_one_ingredients).2

theorem bounded_degree_height_conclusions : SharpIdealPairInequality ∧ SharpIdealInequality :=
    ⟨(main_consequences slope_one_ingredients).1, (main_consequences slope_one_ingredients).2.1⟩

end ArithmeticCore.ExplicitTowerBounds
