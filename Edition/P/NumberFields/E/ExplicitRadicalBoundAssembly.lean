/- Reading edition
Combines graph Witt family bounds and auxiliary estimates with height recursion and two
further hypotheses to establish the explicit radical bound statement.
-/

import P.NumberFields.N.NormalizedWitnessWeightReduction
import P.NumberFields.G.GraphWittFamilyMap
import P.NumberFields.G.GraphWittDegreeAndHeightBounds
import P.NumberFields.L.LogHouseProductAndNormBounds
import P.NumberFields.F.FrobeniusPowerEvaluationAtWittUnits
import P.NumberFields.B.BoundedShearBezoutIdentity
import P.NumberFields.W.WittFactorizationFromBezout
import P.NumberFields.W.WitnessSystemsFromPlaceBounds
import P.NumberFields.S.SecondStageMembershipAssembly
import P.NumberFields.E.ExplicitPointBoundComputability
import P.Arithmetic.C.ComputableRootAuxiliaryFamilies

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.Gadget.LocalCertificateExistence

theorem certificate_bound_valid (hT : heightRecursionProperties) (hPlaceBounds : fractionalIdealPlaceBounds) (hSR : boundedIntegralRemainder) : BoundTransferLaw certificateBound2 :=
  fun B hB q n hq => coord_dual_reduction_of_estimates map_graph_witt_family dependenceHeightBound log_house_product_and_norm_bounds frobenius_power_eval_ne_zero exists_bounded_shear_bezout exists_witt_factorization
    (Data2.graph_data_of_place_and_remainder hPlaceBounds hSR) MonicPolynomialData.second_stage_membership2 hT B _ _ _ q n hq (auxiliary_polynomial_family_exists q) hB

end ArithmeticCore.NumberFields.CoordDual
