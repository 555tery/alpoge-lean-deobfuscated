/- Reading edition
Packages the arithmetic inputs and derives parameter relations, monic generators and
effective point models at successive projective growth levels.
-/

import P.ExplicitBounds.P.ProjectiveEstimateLevelAssembly
import P.ExplicitBounds.R.RationalTangentSystemsAndHeightRelations
import P.ExplicitBounds.E.EffectivePointModelRequirements
import P.Vojta.D.DiophantineHeightBoundStatements
import P.ExplicitBounds.D.DiophantineHeightStatements
import P.AdditionalResults.T.TowerBoundAbcStatements

namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta

structure PointModelIngredients : Prop where
  additionLawsExistIff : GrowthProperties
  height : holdsAfterForwardStep ArithmeticCore.V.Vojta.QuotientHeightBound
  root : holdsAfterForwardStep ArithmeticCore.V.Vojta.Derivative2.RootHeightBound
  kernel : holdsAfterForwardStep BoundedPolynomialKernel
  inverse : holdsAfterForwardStep BoundedInverseAtRoot
  parameters : ParameterRelationFromKernel
  factor : FactorHeightFromDerivativeBounds
  generator : ForwardStepReduction
  model : PointModelFromMonicGenerator

variable (s : PointModelIngredients) (a : ℕ)
include s

theorem holds_at_successor_level {P : (ℕ → ℕ) → Prop} (h : holdsAfterForwardStep P) (j : ℕ) :
    P (importedProjectiveLevelBound a (j + 1)) :=
  h a _ _ (forward_step_of_level_lt s.additionLawsExistIff j.succ_pos)

theorem parameter_relation_at_level_add_two (j : ℕ) : RegularSystemElimination a (importedProjectiveLevelBound a (j + 2)) :=
  s.parameters a _ _ (forward_step_of_level_lt (i := 1) s.additionLawsExistIff (by omega)) (holds_at_successor_level s a s.kernel 0)

theorem monic_generator_at_level_three : BoundedMonicGenerator a (importedProjectiveLevelBound a 3) :=
  s.generator a _ _ (forward_step_of_level_lt (i := 2) s.additionLawsExistIff) (holds_at_successor_level s a s.height 1)
      (parameter_relation_at_level_add_two s a 0)
    (s.factor a _ _ (forward_step_of_level_lt (i := 1) s.additionLawsExistIff) (holds_at_successor_level s a s.root 0)
        (holds_at_successor_level s a s.height 0))

theorem point_model_above_level_four (lift : DifferentialSpecialization.RationalExtensions.RegularSystemLift)
    (free : ArithBounds.FrameSpecialization.IndependentVariableSpecialization)
    (covers : ArithBounds.FrameSpecialization.RootRelationSpecialization) : HoldsAbove (importedProjectiveLevelBound a 4)
        (EffectivePointModel a) := fun _ h =>
  s.model lift free covers a _ _ (step_eq_top_of_le_neg s.additionLawsExistIff h) (holds_at_successor_level s a s.height 2)
      (parameter_relation_at_level_add_two s a 1)
    (monic_generator_at_level_three s a) (holds_at_successor_level s a s.inverse 2)

end ArithBounds.ProjectiveEstimates.OrderedLevels
