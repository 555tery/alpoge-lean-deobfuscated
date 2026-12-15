/- Reading edition
Combines a tangent height step, a derivative growth estimate, and auxiliary descent
results to establish the rational extension statement.
-/

module
public import P.Vojta.R.RationalExtensionDescentAssembly
public import P.Vojta.S.SubstitutionCoefficientSlices
public import P.Vojta.S.SubstitutionIteratedDerivatives
public import P.Vojta.S.SmallPolynomialSizeBound
public import P.Vojta.T.TangentHeightStepAssembly
public import P.Vojta.P.ProjectiveLevelGrowth
public import P.Vojta.P.ProjectiveLevelHeightGap
public import P.Vojta.D.DerivativeGrowthRatioBound
public import P.Vojta.R.RegularRationalExtensionSelection
public import P.Vojta.C.ConditionalEncodingAssembly

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly
open SubstMap

theorem rational_extension_by_descent : RationalExtensionReduction :=
  rationalExtension_of_components relation_of_subst_eq_zero substitution_cut_holds small_polynomial_norm_bound main_result_of_auxiliary_bounds levelBound4 projective_level_height_gap ratioConstraints extension_selection_of_forward_step boundedRationalExtension

end ArithmeticCore.V.AtlasAssembly
