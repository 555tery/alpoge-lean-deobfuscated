/- Reading edition
Combines the proved torus expansion, product action, shear frame, cone decomposition, and
indicator estimates to establish Gaussian Witt action approximation.
-/

import P.NumberFields.G.GaussianWittApproximationAssemblyPart3
import P.NumberFields.T.TorusProductOperatorExpansionPart3
import P.NumberFields.A.ApproximateWittActionFromProductsPart3
import P.NumberFields.W.WittShearFrameByReductionPart3
import P.NumberFields.S.ShearedIndicatorConeDecompositionPart3
import P.NumberFields.O.OrderedProductIndicatorEigenEstimatePart3
import P.NumberFields.G.GaussianWittApproximationReductionPart3

namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation

theorem gaussian_witt_action_approximation : ArithmeticCore.NumberFields.gaussianWittActionApproximation :=
  gaussian_approximation_of_criteria gaussian_approximation_reduction torus_operator_expansion
      approximate_action_of_witt_products sheared_identity_is_frame sheared_indicator_cone_decomposition
      ordered_prod_indicator_is_eigen

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
