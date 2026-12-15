/- Reading edition
Combines sparse quadratic character independence, the theta–eta transformation and a
nonarchimedean modular value bound to show theta sums are nonvanishing at the j-pole.
-/

import P.Arithmetic.S.SumNonvanishingFromIndependence
import P.Consequences.S.SparseQuadraticCharacterIndependence
import P.Arithmetic.T.ThetaEtaInitialCoefficientRecovery
import P.Arithmetic.W.WeilEntriesNonarchimedeanUnits
import P.Arithmetic.R.ResidueCharactersAndThetaShellActions
import P.Arithmetic.P.PadicEmbeddingAboveConstruction
import P.Arithmetic.N.NonarchimedeanVandermondeDetection
import P.Arithmetic.N.NormalizerSumsAndModularExpansions

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults

theorem theta_sum_nonvanishing_at_j_pole (hSparseIndep : SparseQuadraticCharacterIndependence) (hThetaEta :
    ThetaEtaTransformationAndExpansion)
    (hValueAux4 : NonarchimedeanModularValueBound) : ThetaSumNonvanishingAtJPole :=
  normalizer_modular_form_of_inputs hThetaEta (theta_eta_qexp_of_transformation hThetaEta) hValueAux4
    (theta_shell_reduction_of_inputs (sl2_sum_nonvanishing_of_independence hSparseIndep) weil_entries_integral_units)
    padic_embedding_above unit_detection_of_vandermonde

theorem j_pole_nonvanishing_of_modular_bounds : JPoleNonvanishingOfModularBounds :=
  fun _ hThetaEta hValueAux4 => theta_sum_nonvanishing_at_j_pole sparse_quadratic_char_independence hThetaEta hValueAux4

end ArithmeticCore.ExtendedVars.RationalPlaces
