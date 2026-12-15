/- Reading edition
Packages pivot selection, elimination, model choice and section construction with a
supplied model hypothesis and derives the construction bound from closure and
specialization results.
-/

import P.ExplicitBounds.P.ProjectiveBoundsFromLevelEight
import P.ExplicitBounds.E.ExplicitTripleTowerHeightBound
import P.ExplicitBounds.R.RescaledAuxiliarySectionConstruction
import P.ExplicitBounds.R.RationalPlaceModelSelection
import P.ExplicitBounds.A.ArithmeticModelTangentTransfer
import P.AdditionalResults.T.TripleExponentialSharpInequality
import P.ExplicitBounds.I.IntegralSizeClosureProperties
import P.ExplicitBounds.C.CoefficientBoundsFromSizes
import P.ExplicitBounds.I.IntegralConjugatesAndHeightBounds
import P.ExplicitBounds.I.IntegralClosureRootLifting

namespace ArithBounds.ProjectiveEstimates.LevelBounds
open ProjectiveEstimates.OrderedLevels

theorem model_ingredients_of_model (model : encodingReduction) : ProofComponents :=
  ⟨leadPermutationStatement_holds, leading_minor_elimination, chartSelection_holds, auxiliary_section_construction,
      model, section_bound_of_addition_laws⟩

theorem construction_bound_of_closure : Construction6.SumProductStateReduction2
    Construction6.SumProductStateReduction2.stateReductionBound :=
    fun _ _ _ _ _ _ S hd hX hdb hrel =>
  Construction6.SumProductStateReduction2.nonempty_reduced_state_of_small_relation Construction6.small_polynomial_calculus Construction6.integral_size_closure
      Construction6.specialization_exists Construction6.root_size_bound Construction6.root_lifts
    (Construction6.height_bound_of_conjugate_estimates Construction6.integral_size_closure (Construction6.small_poly_of_integral_size
        Construction6.specialization_exists)) (fun _ => le_rfl) S hd hX hdb hrel

end ArithBounds.ProjectiveEstimates.LevelBounds
