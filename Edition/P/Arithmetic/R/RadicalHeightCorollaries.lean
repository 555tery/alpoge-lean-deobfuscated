/- Reading edition
Combines addition laws, torsion valuation bounds, the torsion product identity,
uniformization and variable changes to derive height or radical bounds, height bounds and
a uniform prime bound.
-/

import P.Arithmetic.M.ModularInputsMainAssembly
import P.Consequences.M.Mod24ThetaWeightEigenfunction
import P.Consequences.E.ExplicitFiniteWeilRepresentation
import P.Arithmetic.T.ThetaEtaMainAssembly
import P.Consequences.I.IntegralDiscriminantBasisExpansion
import P.Consequences.M.ModularValueBoundsViaSymmetricTranslates
import P.Consequences.M.ModularValueGaloisCompatibility
import P.Consequences.E.EisensteinFormsGaloisAction
import P.Consequences.F.FundamentalDomainUniformizationBound
import P.Consequences.T.ThetaRealizationFromModularTransformations
import P.Consequences.S.SparseQuadraticCharacterIndependence
import P.Consequences.Q.QuadraticSumNonvanishingByIndependence
import P.Arithmetic.J.JPoleThetaSumNonvanishing
import P.Consequences.J.JPoleBoundsViaTorsionWedgeIdentities
import P.Consequences.A.AnisotropicQuadraticBoxCounting
import P.Consequences.W.WeilAmbiguityFunctionBound
import P.Consequences.U.UnaryThetaConcentrationEstimates
import P.Consequences.C.CuspNonvanishingFromThetaEstimates
import P.Consequences.C.CyclotomicAlternativeAssembly
import P.Arithmetic.L.LocalBoundsFromTorsionRealization
import P.Consequences.R.RadicalAlternativeAssembly
import P.Consequences.H.HeightAndPrimeBoundsFromRadicalAlternative
import P.Arithmetic.G.GaussianCurveCartanNormalizerImage

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults

theorem radical_height_uniform_bounds (hReduce9 : TruncatedXAdditionLaw) (hLocal8 : TorsionProductValuationBounds)
    (hTorsionProd : GeometricTorsionProductIdentity)
    (hUniformization4 : ComplexUniformization3) (hFinal19 : VariableChangePointEquivalence) :
    heightOrRadicalBound ∧ heightBoundStatement ∧ uniformPrimeBound :=
  main_bounds_of_modular_inputs theta_weight_exists exists_weil_representation theta_eta_transformation_expansion
      level_one_discriminant_expansion
    modular_value_bound_of_expansion modular_value_galois_compatibility eisenstein_forms_galois_action
        bounded_fundamental_domain_modulus theta_realization_of_modular_data
    sparse_quadratic_char_independence sum_nonvanishing_of_independence2 j_pole_nonvanishing_of_modular_bounds
        j_pole_bound_of_torsion_data anisotropic_box_count_bound
    matrix_coefficient_ambiguity_bound unary_theta_concentration_bounds2 cusp_nonvanishing_of_theta_estimates
        cyclotomic_alternative_of_theta_data_proof
    local_bounds_of_torsion_realization radical_alternative_of_local_bounds_proof consequences_of_radical_alternative
        hReduce9 hLocal8 hTorsionProd hUniformization4 hFinal19

theorem height_or_radical_bound_of_inputs (hReduce9 : TruncatedXAdditionLaw) (hLocal8 : TorsionProductValuationBounds)
    (hTorsionProd : GeometricTorsionProductIdentity)
    (hUniformization4 : ComplexUniformization3) (hFinal19 : VariableChangePointEquivalence) : heightOrRadicalBound :=
  (radical_height_uniform_bounds hReduce9 hLocal8 hTorsionProd hUniformization4 hFinal19).1

theorem height_bound_of_inputs (hReduce9 : TruncatedXAdditionLaw) (hLocal8 : TorsionProductValuationBounds)
    (hTorsionProd : GeometricTorsionProductIdentity)
    (hUniformization4 : ComplexUniformization3) (hFinal19 : VariableChangePointEquivalence) : heightBoundStatement :=
  (radical_height_uniform_bounds hReduce9 hLocal8 hTorsionProd hUniformization4 hFinal19).2.1

theorem uniform_prime_bound_of_inputs (hReduce9 : TruncatedXAdditionLaw) (hLocal8 : TorsionProductValuationBounds)
    (hTorsionProd : GeometricTorsionProductIdentity)
    (hUniformization4 : ComplexUniformization3) (hFinal19 : VariableChangePointEquivalence) : uniformPrimeBound :=
  (radical_height_uniform_bounds hReduce9 hLocal8 hTorsionProd hUniformization4 hFinal19).2.2

theorem consequence_of_torsion_product_identity (hTorsionProd : GeometricTorsionProductIdentity) : GaussianCurveCartanImage :=
  gaussian_cartan_image_of_torsion hTorsionProd

end ArithmeticCore.ExtendedVars.RationalPlaces
