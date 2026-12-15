/- Reading edition
Obtains minimal flat Liouville data from hardness of fine approximation and uses the
resulting witness to construct a Gaussian filtration model.
-/

import P.Arithmetic.S.SignedDigitScaleLatticeEncoding
import P.Auxiliary.F.FineApproximationHardness
import P.AdditionalResults.F.FourModuleCombinedImport

namespace ArithmeticCore.G
open AuxiliaryTheory

theorem conclusion_of_existence_witness : HasGaussianFiltrationModel :=
  let ⟨c⟩ := SignedSumProduct.hard_fine_approx.minimalFlatData_nonempty
  PlanarValuation.transportModel c

end ArithmeticCore.G
