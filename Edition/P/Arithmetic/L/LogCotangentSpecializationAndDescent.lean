/- Reading edition
Derives a logarithmic cotangent estimate with degree adjusted growth and combines
effective bounds, logarithmic form descent and affine closed specialization.
-/

import P.Arithmetic.F.FourJumpLogCotangentEstimate
import P.Arithmetic.L.LangSpecializationHeightBound
import P.Consequences.S.SpecialisationAffineCombinations
import P.Consequences.I.InfiniteCosetsFromRestrictedLogForms
import P.Consequences.I.IntegralPrimitiveElementSpecialisation
import P.Consequences.V.VanishingOfExactLogFormCombinations
import P.Consequences.C.ClosedLogFormsAndInvariantDerivations
import P.Consequences.D.DescentOfLogFormCombinations
import P.Consequences.L.LogFormSpecialisationContradiction
import P.Consequences.N.NondegeneratePolynomialReduction
import P.Consequences.K.KeyInequalityReduction

namespace ArithmeticCore.Effective.LogCotangent2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2

theorem degree_adjusted_cotangent_estimate :
    UniformCosetOrHeightBound (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst) (growthValue
        (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst)) :=
  extend_bound_using_infinite_cosets specialisation_affine_closed _ _ four_jump_log_cotangent_estimate

theorem offCosetsWithIff : CosetOrHeightBound := arithmetic_effective_holds _ _ degree_adjusted_cotangent_estimate

theorem log_form_descent_and_specialization : OrdinaryFiniteCosetDecomposition :=
  reduce_key_inequality_of_aux
    (polynomial_reduction_of_nondegeneracy (derivation_field_of_no_exact_forms exact_log_form_combination_vanishes)
        log_form_combination_descent (no_specialisation_holds
        ArithmeticCore.EffectiveDiophantineBounds2.unbounded_specialization_conductor)) specialisation_affine_closed

end ArithmeticCore.Effective.LogCotangent2
