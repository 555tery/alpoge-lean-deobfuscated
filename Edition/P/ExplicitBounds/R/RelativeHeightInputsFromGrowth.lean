/- Reading edition
Combines growth properties with quotient height, root height, kernel, inverse, parameter,
and factor estimates to assemble the relative height inputs.
-/

import P.ExplicitBounds.E.EffectivePointModelLevelAssembly
import P.ExplicitBounds.Q.QuotientHeightFromCoefficientNorms
import P.ExplicitBounds.R.RootHeightFromPolynomialEvaluation
import P.ExplicitBounds.K.KernelBoundsAfterGrowth
import P.ExplicitBounds.B.BoundedInverseViaResultants
import P.ExplicitBounds.M.MultivariateDivisorHeightBound
import P.ExplicitBounds.R.RegularSystemEliminationStep
import P.ExplicitBounds.G.GenericRelationFromFieldExtension
import P.ExplicitBounds.G.GenericRelationDerivativeExtraction
import P.ExplicitBounds.M.MinimalFactorAtIndependentParameters
import P.ExplicitBounds.E.EffectiveMonicRelationAssembly
import P.ExplicitBounds.O.OrderedLevelBoundAssembly

namespace ArithBounds.ProjectiveEstimates.WittBounds
open ProjectiveEstimates.OrderedLevels

theorem relative_height_inputs_of_growth (additionLawsExistIff : GrowthProperties) : PointModelIngredients where
  additionLawsExistIff := additionLawsExistIff
  height := quotient_height_after_forward_step
  root := root_height_after_forward_step
  kernel := kernel_bound_after_forward_step
  inverse := inverse_bound_after_forward_step
  parameters := regular_system_elimination_step
  factor := mv_divisor_height_bound_step
  generator := effective_monic_relation_of_inputs generic_relation_from_elimination generic_derivative_extraction
      minimal_factor_extraction
  model := ProjectiveEstimates.WittBounds.point_model_above_level_four

end ArithBounds.ProjectiveEstimates.WittBounds
