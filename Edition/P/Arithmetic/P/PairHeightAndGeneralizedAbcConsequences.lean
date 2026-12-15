/- Reading edition
Combines independent section estimates and auxiliary polynomial arguments to derive pair
height bounds, unbounded specialization conductor, generalized abc and hypersurface
non-density.
-/

import P.Vojta.P.PrimeSelectionToArithmeticCorollaries
import P.Vojta.W.WittInputsAndLatticeCore
import P.Vojta.A.ArithmeticQuotientDeterminantBounds
import P.Vojta.W.WittConstructionAssembly
import P.Vojta.F.FrameCriterionFromAuxiliaryPolynomials

namespace ArithmeticCore
open StatementData

theorem V.transfer_step_of_auxiliary_polynomial : V.ModelReductionStep :=
  V.AuxiliaryTower.frame_height_of_auxiliary_polynomials V.auxiliaryPolynomials_holds
      (V.WittConstruction.witt_construction_of_iter_regular V.witt_polynomial_inputs_hold)

theorem V.binomialRowFactor : V.TransferCertificate Set.univ :=
    V.transfer_certificate_univ V.QuotientClosure.independent_sections_of_period_bounds
    V.transfer_step_of_auxiliary_polynomial

theorem uniform_model_pair_height : UniformModelPairHeightConjecture :=
    V.uniform_model_pair_height V.QuotientClosure.independent_sections_of_period_bounds
    V.transfer_step_of_auxiliary_polynomial

theorem pair_height : PairHeightConjecture := V.pair_height V.QuotientClosure.independent_sections_of_period_bounds
    V.transfer_step_of_auxiliary_polynomial

theorem unbounded_specialization_conductor : UnboundedSpecializationConductor :=
    V.unbounded_specialization_conductor V.QuotientClosure.independent_sections_of_period_bounds
    V.transfer_step_of_auxiliary_polynomial

theorem generalized_abc : GeneralizedAbcConjecture :=
    V.generalized_abc V.QuotientClosure.independent_sections_of_period_bounds V.transfer_step_of_auxiliary_polynomial

theorem hypersurface_non_density : HypersurfaceNonDensity :=
    V.hypersurface_non_density V.QuotientClosure.independent_sections_of_period_bounds
    V.transfer_step_of_auxiliary_polynomial

end ArithmeticCore
