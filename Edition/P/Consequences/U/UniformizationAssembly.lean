/- Reading edition
Combines compatible period pairs, complex uniformization, the torsion product identity, a
lattice period lower bound, and the GL2 subgroup dichotomy to obtain a downstream
statement about elliptic curves.
-/

import P.Consequences.M.ModPGaloisRepresentationImage
import P.Consequences.G.GaloisImageAssembly
import P.Consequences.U.UnipotentEigenvectorRigidity
import P.Consequences.N.NonsurjectivePrimeHeightBound
import P.Consequences.N.NonarchimedeanTorsionIntegrality
import P.Consequences.R.ReducedLatticeWeierstrassBounds
import P.Consequences.H.HalfPeriodDerivativeEstimate
import P.Consequences.H.HalfPeriodDiscriminantIdentity
import P.Consequences.H.HalfPeriodComponentAssembly
import P.Consequences.M.MatrixColumnSpaceRank
import P.Consequences.C.ColumnBasisWeierstrassAssembly
import P.Consequences.I.IteratedWeierstrassDerivativePolys
import P.Consequences.D.DerivativePolynomialAssembly
import P.Consequences.S.SubspaceTorsionAuxiliaryEstimates
import P.Consequences.T.TrigInterpolationStripBound
import P.Consequences.D.DiskSamplingMaxBound
import P.Consequences.S.SineProductWeierstrassBounds
import P.Consequences.C.ComplexPigeonholeCombinations
import P.Consequences.T.TranscendenceParameterInequalities
import P.Consequences.E.EllipticHeightEstimateAssembly
import P.Consequences.B.BaseSupportedEliminationInstance
import P.Consequences.C.ComplexEmbeddingHeightEstimate
import P.Consequences.H.HomogenizedPolynomialHeightBound
import P.Consequences.L.LocalToGlobalCoordinateHeights
import P.Consequences.N.NonarchimedeanTorsionRescaling
import P.Consequences.U.UniformizationTorsionCoordinates
import P.Consequences.D.DescentOfTranslatedTorsionPoints
import P.Consequences.T.TorsionCoordinateLocalBounds
import P.Consequences.H.HalfPeriodCubicDerivativeProduct
import P.Consequences.N.NormalizedLatticePeriodEstimates
import P.Consequences.E.EllipticPolynomialValueLowerBound

namespace ArithmeticResults.EllipticTorsionTheory

open StatementData

theorem assemble_uniformization_consequence (hU : CompatiblePeriodPairExists) (hKeyLe : ComplexUniformization3)
    (hTB : GeometricTorsionProductIdentity)
    (hSP : LatticePeriodLowerBound) (hPowLe8 : GLTwoSubgroupDichotomy) (hD : PrimeToPSubgroupClassification) :
    ExplicitPrimeBoundConjunction := by
  have hLogLeS : WeierstrassPBounds := weierstrassP_bounds
  have hAdmissible31 : HalfPeriodSecondDerivativeBounds := half_period_derivative_bound
  have hLatticeBound2 : ComplexTorsionXBound := lattice_bound_from_curve hU hKeyLe hSP hLogLeS hAdmissible31
  have hDL : PeriodAndPolynomialValueBounds :=
    EllipticHeightBounds.elliptic_estimate_of_auxiliary_bounds EllipticHeightBounds.complex_embedding_height_bound
      EllipticHeightBounds.log_height_aeval_int_le
      EllipticHeightBounds.height_bound_of_local_bounds
      EllipticHeightBounds.torsion_x_bound_of_integral_case
      EllipticHeightBounds.wp_torsion_of_uniformization
      EllipticHeightBounds.translated_torsion_of_wp_torsion
      EllipticHeightBounds.torsion_coordinate_bounds_of_local
      EllipticHeightBounds.half_period_product_of_uniformization
      EllipticHeightBounds.normalized_period_bounds_of_estimates
      EllipticHeightBounds.elliptic_bounds_of_height_estimates
      hKeyLe hSP hAdmissible31 torsion_x_integral_bound hLatticeBound2
  have hAF : AuxiliaryCombinationExists :=
    parameter_choice_assembly strip_interpolation_bound disk_interpolation_bound
        (sine_product_bounds_of_wp_estimates hLogLeS) exists_close_digit_combinations
  have hLE : CompatibleTorsionPrimeBound :=
    auxiliary_function_exists hLogLeS hSP hDL (half_period_consequence hAdmissible31 hDL)
      (column_basis_bound_assembly column_orthonormal_bound hLogLeS) (derivative_polynomial_assembly
          exists_iterated_deriv_polys hDL) hAF base_supported_elimination_power
  exact exceptional_prime_bound (galois_image_assembly hU hKeyLe hTB (galois_image_reduction hPowLe8 hD)) hLE
    normalizer_case_excluded

end ArithmeticResults.EllipticTorsionTheory
