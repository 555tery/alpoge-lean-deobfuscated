/- Reading edition
Applies the high-degree coefficient reduction to five established auxiliary estimates,
leaving the weighted span laws and two further hypotheses as assumptions.
-/

import P.Arithmetic.H.HighDegreeCoefficientReduction
import P.Arithmetic.W.WittSegmentColumnCoefficientBounds
import P.Arithmetic.D.DirectionalWittSlotDegreeBounds
import P.Arithmetic.T.TranslatedWittVariableVanishing
import P.Arithmetic.W.WittTranslationCoefficientDescent
import P.Arithmetic.C.ColumnEvaluationFiltration

namespace ArithmeticCore.FixedDegree2

theorem cone_auxiliary_bound : HighDegreeCoeffAssembly :=
  cone_bound_of_auxiliary_estimates segment_column_coeff_weight_bounds directional_slot_degree_bound translated_witt_vanishing all_coeff_mem_of_translation_bounds column_evaluation_filtration_bound

end ArithmeticCore.FixedDegree2
