/- Reading edition
Combines kernel, height and factor bounds to obtain parameter relations from level two,
monic generators at level three and point models above level four.
-/

import P.Vojta.P.ProjectiveLevelBoundAssembly
import P.Vojta.R.RationalTangentSystemsAndScaledEmbeddings
import P.Vojta.R.RegularSystemWeightCut
import P.Arithmetic.P.PairedCoordinateGrowthScales
import P.CoordinateModels.W.WittLimitLatticeConstruction

namespace ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Vojta

structure ProjectiveModelInputs : Prop where
  additionLawsExistIff : GrowthIterationProperties
  height : holdsAfterForwardStep QuotientHeightBound
  root : holdsAfterForwardStep Lang2.ImplicitDerivativeHeightBound
  kernel : holdsAfterForwardStep boundedLinearSolution
  inverse : holdsAfterForwardStep BoundedInverseAtRoot
  parameters : algebraicRelationFromLinearSolutions
  factor : divisorHeightFromRootHeight
  generator : EffectiveMonicRelation
  model : boundedSpecializationStep

variable (s : ProjectiveModelInputs) (a : ℕ)
include s

theorem of_forward_step_at_succ_level {P : (ℕ → ℕ) → Prop} (h : holdsAfterForwardStep P) (j : ℕ) : P (importedProjectiveLevelBound a (j + 1)) :=
  h a _ _ (forward_step_projective_level_of_lt s.additionLawsExistIff j.succ_pos)

theorem regular_system_elimination_at_level_add_two (j : ℕ) : boundedAlgebraicRelation a (importedProjectiveLevelBound a (j + 2)) :=
  s.parameters a _ _ (forward_step_projective_level_of_lt (i := 1) s.additionLawsExistIff (by omega)) (of_forward_step_at_succ_level s a s.kernel 0)

theorem monic_generator_at_level_three : EffectiveMonicGeneratorExists a (importedProjectiveLevelBound a 3) :=
  s.generator a _ _ (forward_step_projective_level_of_lt (i := 2) s.additionLawsExistIff) (of_forward_step_at_succ_level s a s.height 1)
      (regular_system_elimination_at_level_add_two s a 0)
    (s.factor a _ _ (forward_step_projective_level_of_lt (i := 1) s.additionLawsExistIff) (of_forward_step_at_succ_level s a s.root 0)
        (of_forward_step_at_succ_level s a s.height 0))

theorem point_model_from_relative_height_bounds (lift : HeightBounds3.SubstMap.RegularSystemExtension)
    (free : FrameSpecialization.IndependentRelationsSpecialize)
    (covers : FrameSpecialization.FrameRelationsSpecialize) : HoldsAbove (importedProjectiveLevelBound a 4) (boundedHeightSpecialization a) := fun _ h =>
  s.model lift free covers a _ _ (step_eq_top_of_le_neg s.additionLawsExistIff h) (of_forward_step_at_succ_level s a s.height 2)
      (regular_system_elimination_at_level_add_two s a 1)
    (monic_generator_at_level_three s a) (of_forward_step_at_succ_level s a s.inverse 2)

end ArithmeticCore.V.FourPointHypotheses
