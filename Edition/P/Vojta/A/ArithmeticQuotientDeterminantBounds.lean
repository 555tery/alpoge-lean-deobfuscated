/- Reading edition
Combines arithmetic estimates for quotient determinants to derive independent sections
from period bounds under the prescribed growth step.
-/

import P.Vojta.L.LogHouseAndIdealElementBounds
import P.Vojta.A.ArithmeticConsequencesOfHouseBounds
import P.Vojta.C.CongruenceLatticeArithmeticReduction
import P.Vojta.R.RelationBoundParameterScaling
import P.Vojta.W.WeightedMatrixDescentGrowth
import P.Vojta.W.WeightedChartProductsAndLifts
import P.Vojta.W.WittDeterminantVanishingAssembly
import P.Vojta.W.WittVanishingArithmeticIngredients
import P.Vojta.W.WittRelationsAndIntegralLifting
import P.Vojta.A.ArithmeticLatticeConvolution
import P.Vojta.L.LinearPeriodQuotientConstruction
import P.Vojta.W.WeightedSectionsFromQuotientCharts
import P.Vojta.D.DegreeOnePeriodBoundAssembly
import P.Vojta.W.WittInputsAndLatticeCore

namespace ArithmeticCore.V.QuotientClosure

theorem independent_sections_of_period_bounds : TrivialCaseReduction :=
  independent_sections_of_period_inputs witt_polynomial_inputs_hold lifting_of_chart_regularity lattice_core_holds
      period_height_bounds exists_ideal_element_place_upper_bound arithmetic_bounds_of_house_bounds
      lattice_arithmetic_reduction scaled_bound_of_relation
    exists_uniform_bound2 witt_det_product_vanishing ratio_ingredients_of_witt_vanishing
        ratio_bound_of_lifting_ingredients lattice_convolution_of_arithmetic exists_quotient_of_linear_period
        weighted_sections_of_quotient_bounds independent_sections_of_auxiliary_bounds

end ArithmeticCore.V.QuotientClosure
