/- Reading edition
Combines the character construction and coordinate lifting results to establish Witt
duality lifting for every prime and finite family of depths.
-/

import P.NumberFields.W.WittBranchSelectorEvaluation
import P.NumberFields.I.IntegerWittCharacterSpecialization
import P.NumberFields.W.WittCharacterProductConstantTerm
import P.NumberFields.W.WittCharacterGeneratorEvaluation
import P.NumberFields.T.TruncatedWittOperatorApproximation
import P.NumberFields.W.WittCharacterConstructionFromEstimatesPart3
import P.NumberFields.W.WittRepresentationFactorization
import P.NumberFields.W.WittCharacterCoordinateFiltration
import P.NumberFields.W.WittCharacterShiftedProduct
import P.NumberFields.W.WittTailPolynomialEvaluation
import P.NumberFields.W.WittRefactorizationErrorBound
import P.NumberFields.A.ApproximateWittCharacterLift
import P.NumberFields.W.WittDualityFromCharactersAndLiftsPart3

namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open ArithmeticCore.NumberFields

theorem witt_duality_lifting : wittDualityLiftingStatement :=
  witt_duality_of_character_and_lift (character_data_of_approximations (approximation_of_truncated_operators
      (character_generator_evaluation branch_selector_evaluation)) integer_character_specialization
      constant_coeff_character_product)
    (approximate_character_lift (witt_representation_factorization branch_selector_evaluation)
        character_factor_filtration_bound witt_character_shifted_product (tail_polynomial_evaluation
        branch_selector_evaluation) (witt_character_reduction branch_selector_evaluation))

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
