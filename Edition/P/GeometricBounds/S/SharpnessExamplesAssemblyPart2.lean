/- Reading edition
Combines prime selection results with cone inputs to establish all four sharpness
statements showing that the root height, separation and approximation bounds cannot be
substantially improved.
-/

import P.GeometricBounds.S.SharpnessStepInstances
import P.GeometricBounds.D.DiscriminantRootFormula
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields

namespace ArithmeticCore.MilnorWood2

theorem sharp_inequalities_and_all_degrees : RootsHeightSharp ∧ RootsHeightSharpOverField ∧ MonicSeparationSharp ∧ ApproximationSharp :=
  AbcCriteria.slope_one_ingredients.top ArithmeticModel.discr_root_formula ArithmeticModel.finite_place_facts

end ArithmeticCore.MilnorWood2
