/- Reading edition
Packages point model, algebraic and tangent system hypotheses and combines them to derive
level nine bounds and two further arithmetic conclusions.
-/

import P.Vojta.P.ProjectiveEstimateAssemblyPart2
import P.Vojta.S.ScaledEmbeddingGeneratorStatements
import P.Vojta.R.RationalTangentHeightGapRequirements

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

structure NormalBoundIngredients : Prop where
  linear : HeightGrowth.NoetherNormalization2
  relation : HeightGrowth.AlgebraicDependenceBound
  zeros : HeightGrowth.NullstellensatzFromDependence
  rank : HeightGrowth.CertificateFromNullstellensatz
  small : HeightGrowth.ConstructibleImpliesSmallSolution
  transfer : HeightGrowth.ConstructibleImpliesHeightTransfer
  degree : integralEquationFromNormalization
  witness : genericGeneratorsFromIntegralEquation
  uniform_bounds_of_system_bounds : definabilityFromForwardStep
  traces : integralGeneratorDenominatorBound
  reduction9 : PointBoundReduction
  fields : ScaledPointBound

structure TangentTransferInputs : Prop where
  tangent : holdsAfterForwardStep TangentUniquenessAndQuotientBounds
  next : TangentReductionFromWeightCutout
  zeroParamBound : ZeroParameterBoundFromRelations
  heightGap : HeightGapRelationFromReduction
  auxiliary_structure_of_components : TangentBoundFromDetBound
  lim_mem : NonzeroTangentExtension
  coherence : IteratedGrowthTripleTowerBound
  frames : rationalHeightGapBound
  pairing_radical_bound : ConsequenceOfRationalHeightGap

variable (s : ProjectiveModelInputs) (a : ℕ)
include s

theorem of_forward_step_at_succ_level {P : (ℕ → ℕ) → Prop} (h : holdsAfterForwardStep P) (j : ℕ) : P (importedProjectiveLevelBound a (j + 1)) :=
  h a _ _ (forward_step_projective_level_of_lt s.additionLawsExistIff j.succ_pos)

theorem regular_system_elimination_at_level_add_two (j : ℕ) : boundedAlgebraicRelation a (importedProjectiveLevelBound a (j + 2)) :=
  s.parameters a _ _ (forward_step_projective_level_of_lt (i := 1) s.additionLawsExistIff (by omega)) (of_forward_step_at_succ_level s a s.kernel 0)

theorem monic_generator_at_level_three : EffectiveMonicGeneratorExists a (importedProjectiveLevelBound a 3) :=
  s.generator a _ _ (forward_step_projective_level_of_lt (i := 2) s.additionLawsExistIff) (of_forward_step_at_succ_level s a s.height 1) (regular_system_elimination_at_level_add_two s a 0)
    (s.factor a _ _ (forward_step_projective_level_of_lt (i := 1) s.additionLawsExistIff) (of_forward_step_at_succ_level s a s.root 0) (of_forward_step_at_succ_level s a s.height 0))

theorem point_model_from_relative_height_bounds (lift : Main7.SubstMap.RegularSystemExtension) (free : Derivations2.IndependentRelationsSpecialize)
    (covers : Derivations2.FrameRelationsSpecialize) : HoldsAbove (importedProjectiveLevelBound a 4) (boundedHeightSpecialization a) := fun _ h =>
  s.model lift free covers a _ _ (step_eq_top_of_le_neg s.additionLawsExistIff h) (of_forward_step_at_succ_level s a s.height 2) (regular_system_elimination_at_level_add_two s a 1)
    (monic_generator_at_level_three s a) (of_forward_step_at_succ_level s a s.inverse 2)

theorem normal_bound_at_level_nine (t : NormalBoundIngredients) (lift : Main7.SubstMap.RegularSystemExtension) (minpoly : Size2.MonicRelationDegreeBound)
    (place : LogJacobianBounds.SeparatingLogValuation) (hDualDerivations : LogJacobianBounds.DualDerivationsExist2) (ext : LogJacobianBounds.DerivationBasisExtensionality) :
    AuxiliaryOrTangentAlternative a (importedProjectiveLevelBound a 9) fun g => 2 ^ importedProjectiveLevelBound a 9 g :=
  have rank := t.rank (t.zeros t.linear t.relation)
  have uniform_bounds_of_system_bounds := t.uniform_bounds_of_system_bounds a _ _ (forward_step_projective_level_of_lt (i := 0) (j := 4) s.additionLawsExistIff)
  t.fields (t.transfer rank) (t.small rank) t.traces a _ _ (forward_step_projective_level_of_lt (i := 4) s.additionLawsExistIff)
    (t.reduction9 lift a _ _ (forward_step_projective_level_of_lt (i := 3) s.additionLawsExistIff) (of_forward_step_at_succ_level s a s.height 2) (regular_system_elimination_at_level_add_two s a 1)
      (monic_generator_at_level_three s a) (of_forward_step_at_succ_level s a s.inverse 2))
    (t.witness place hDualDerivations ext a _ _ (forward_step_projective_level_of_lt (i := 1) s.additionLawsExistIff)
      (t.degree t.linear minpoly a _ _ (forward_step_projective_level_of_lt (i := 0) s.additionLawsExistIff))) uniform_bounds_of_system_bounds.1 uniform_bounds_of_system_bounds.2

theorem joint_bounds_of_tangent_ingredients (u : TangentTransferInputs) (cut : QuantitativeMatrixDescent.CutOutInWeight2) (primeDivisors : AbcCriteria.Assumptions2.RationalFinitePlacePrimeEquivalence)
    (rankOne : AbcCriteria.Compatibility.NonarchimedeanDetRankOneUpdateBound) (le : SmallHeight.PlaceLogJacobianBound) (gate : ∀ a, TangentHeightAuxiliaryBound a (importedProjectiveLevelBound a 9))
    (normal : ∀ a, AuxiliaryOrTangentAlternative a (importedProjectiveLevelBound a 9) fun g => 2 ^ importedProjectiveLevelBound a 9 g) : explicitLogMinorBound ∧ explicitTowerBoundPair :=
  have frames := u.frames s.additionLawsExistIff le s.height u.tangent (u.auxiliary_structure_of_components primeDivisors rankOne) u.lim_mem u.coherence fun a =>
    u.heightGap a (importedProjectiveLevelBound a 9) (forward_step_projective_level_of_lt (j := 10) s.additionLawsExistIff).1 (normal a) (gate a)
      (u.next cut a _ _ (forward_step_projective_level_of_lt (i := 0) s.additionLawsExistIff))
      (u.zeroParamBound a _ _ (forward_step_projective_level_of_lt (i := 2) s.additionLawsExistIff) (of_forward_step_at_succ_level s a s.root 1) (regular_system_elimination_at_level_add_two s a 0))
  ⟨frames, u.pairing_radical_bound frames⟩

end ArithmeticCore.V.FourPointHypotheses
