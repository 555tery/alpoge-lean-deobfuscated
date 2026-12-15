/- Reading edition
Packages auxiliary estimates and place hypotheses, then combines bounded section existence
with model descent to obtain a uniform cone height bound after two growth jumps.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.Q.QuantitativeInputsAssembly

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 CombinedExplicitBoundsForm

def EstimateFromGeneratorsAndDerivations : Prop := BoundedGeneratingCoordinates → LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality → Complete2.IdealSheafHeightBounds.DivisorialPoleValuationExists →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → HeightTransfer2.AlgebraicDerivativeGrowthBound G → EffectiveDerivationBounds.TranscendenceBasisModel G → BoundedDivisorialWitnesses G'
def EstimateFromLocalUnitHeights : Prop := BoundedGeneratingCoordinates → ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G →
  Complete2.IdealSheafHeightBounds.BoundedPlaceJacobianWitness G → ProofSteps.LocalUnitHeightInequality G → LocalFrameEstimates G'
def EstimateFromSharpPairInequality : Prop := ∀ G, Complete2.SharpPairInequality G → GeneratorHeightFrameSumBound G

structure AuxiliaryParameterEstimates : Prop where
  present : BoundedGeneratingCoordinates
  maps : EmbeddingFactsFromDualDerivations
  divisors : VolumeFactsFromRationalEstimates
  power : PoweredReductionFromVolumeFacts
  bounds2 : IntegralBoundsFromWeightEstimates
  clear : LiftConsequence
  subfield : ExpansionDescentFromMonicGenerator
  space : SectionSpanFromPoleBounds
  roundInput : SeparationFromBoundedWitnesses
  round : FrameImprovementFromTensorBounds
  stepInput3 : UnitAlternativeFromImprovement
  step : BasisShrinkingReduction
  steps : NonzeroReductionFromDimensionDrop
  small : NonzeroSectionFromReduction
  upperRay : ConeExtensionFromDualDerivations
  auxiliaryValue2 : TranscendentalValuationExtension
  exists_bounded_uniformizer_quotient : ramifiedPlaceUniformizerBound
  frames : DivisorialFramesFromUniformizers
  powerDegreeTowerBound : DerivationComparisonReduction
  frameEstimate2 : ConeVolumeIntegralOverBase
  laurent : RationalFunctionFieldFacts
  scale : SystemScalingProperties
  cone : ConeFormBoundFromScaling
  slice : NormalizedBoundFromConeDescent
  restrict : UniformizerAndRestrictionFacts
  simple_root_log_derivative_bound : SimpleRootFromUniformizerFacts
  weight_test_cost_bound : BranchTotalsFromRamification
  values : ResidueBoundsFromBoxEstimates
  unitEdge : LocalMajorantsFromDenominators
  hStep39 : DerivationDetReduction
  integral : BaseValuesFromSimpleRoots
  scoreInput : GeneratorFrameBoundFromLocalBounds
  scoreData : FieldFrameBoundFromImprovement
  score : CoordinateSumFromGeneratorSum
  periodBounds_simplify : GlobalSumFromLocalFrameBounds
  initialData9 : GoodReductionFromPlaceFacts
  intermediateData3 : HeightDescentFromPlaceFacts
  placeAbove : IndependentTupleSpecialization
  free : IndependentSpecializationAtJump
  field : GaloisModelFromSpecialization
  solutions : SectionCoordinateBoundFromSize
  forms2 : SpecializedFormsFromCoordinateBounds
  model : FrameReductionImplication
  root : RootSelectionFromSize
  choiceInput : ConeSectionFromBoundedSection
  choice : LocalScalesFromRootSelection
  heightInput3 : ModelHeightFromLocalSectionBounds
  height : UniformHeightFromModelDescent
  hInitialCondition3 : EstimateFromGeneratorsAndDerivations
  assemble9 : EstimateFromLocalUnitHeights
  placeLogSum : EstimateFromSharpPairInequality

structure ConePlaceAndPairInputs (G : ℕ → ℕ) : Prop where
  slot_optional_label_card_le : ProductFormulaProperties
  hFacts : ArithmeticModel.FinitePlaceFacts
  not_dvd_different_of_not_mem : ArithmeticModel.DiscriminantRamificationBound
  comparisonData5 : Curves2.conductorSumLowerBound
  pair : HoldsAbove G^[99 ^ 0] Complete2.IdealSheafHeightBounds.BoundedPlaceJacobianWitness
  regular : HoldsAbove G^[99 ^ 0] ProofSteps.LocalUnitHeightInequality
  placeLogSum : HoldsAbove G^[99 ^ 0] Complete2.SharpPairInequality

variable {G : ℕ → ℕ}

theorem bounded_section_after_four_jumps (t : QuantitativeInputs G) (e : CombinedExplicitBoundsForm.AuxiliaryParameterEstimates) (p : AuxiliaryParameterEstimates) :
    HoldsAbove (jump2 (jump2 (jump2 (jump2 G))))^[99 ^ 1] BoundedNonzeroSection := by
  have h₀ := t.good
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  have h₃ := h₂.jump2
  have h₄ := h₃.jump2
  have haMap := p.maps t.dual t.ext
  have detInvWeight := p.divisors p.present (e.divisorData t.firstInput3 t.extension6 t.derivativeInput)
    (e.dualExtension t.extension6 t.dual t.ext)
  have ul := h₀.holds_above_succ_of_lift 0 fun _ h => e.conductor2 t.conductor _ _ h (t.additionLawsExistIff.at h₀ 0) (t.generator.at h₀ 0)
  have hOrderAux := h₀.holds_above_succ_of_lift 0 fun _ h => e.poleLift t.pole _ _ h (t.additionLawsExistIff.at h₀ 0) (t.generator.at h₀ 0)
  have hAdmissible4 := h₀.holds_above_succ_of_lift 0 fun _ h => e.cut _ _ h (t.additionLawsExistIff.at h₀ 0)
  have cl := h₀.holds_above_succ_of_lift 0 fun _ h => p.clear _ _ h
  have hRescale2 := h₀.holds_above_succ_of_lift 1 fun _ h => p.bounds2 p.present _ _ h (ul.at h₀ 1) (hOrderAux.at h₀ 1)
    (e.pole2 t.pole _ (t.reduceSubspacePreservingImage.at h₀ 1)) (hAdmissible4.at h₀ 1)
  have sp := h₀.holds_above_succ_of_lift 2 fun _ h => p.space t.pole haMap detInvWeight _ _ h (t.additionLawsExistIff.at h₀ 2) (hRescale2.at h₀ 2) (cl.at h₀ 2)
  have hRootHolds := h₀.holds_above_succ_of_lift 0 fun _ h => p.round t.derivativeInput (e.roundData t.unitDrop) _ _ h (t.additionLawsExistIff.at h₀ 0)
    (t.absorb_shift.at h₀ 0) (t.bounded_images_form_sublattice.at h₀ 0)
  have l₁ := t.additionLawsExistIff.next h₀
  have fr := h₁.holds_above_succ_of_lift 0 fun _ h => p.hInitialCondition3 p.present t.dual t.ext t.auxEstimate _ _ h (l₁.at h₁ 0)
    ((t.alg_of_size_finite_card_le2.next h₀).at h₁ 0) (t.logDeriv6.at h₁ 0) (t.model.at h₁ 0)
  have gateValues := h₁.holds_above_succ_of_lift 1 fun _ h => p.roundInput _ _ h (l₁.at h₁ 1) ((t.alg_of_size_finite_card_le2.next h₀).at h₁ 1)
    ((hRescale2.next h₀).at h₁ 1) (fr.at h₁ 1)
  have project2 := h₁.holds_above_jump_of_iterated_lift fun _ h => p.stepInput3 _ _ h ((hRootHolds.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.holds_above_succ_of_lift 0 fun _ h => p.step haMap _ _ h (l₂.at h₂ 0) (((hRescale2.next h₀).next h₁).at h₂ 0)
    ((gateValues.next h₁).at h₂ 0) (project2.at h₂ 0)
  have al := h₃.holds_above_jump_of_iterated_lift fun _ h => p.steps _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.holds_above_succ_of_lift 0 fun _ h => p.small haMap (p.power detInvWeight) _ _ h (((l₂.next h₂).next h₃).at h₄ 0)
    (((((cl.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (((((sp.next h₀).next h₁).next h₂).next h₃).at h₄ 0)
    (al.at h₄ 0)

theorem uniform_cone_height_after_two_jumps (t : QuantitativeInputs G) (p : AuxiliaryParameterEstimates) {H : ℕ → ℕ} (h₀ : Good H) (le : ∀ b, G b ≤ H b)
    (q : ConePlaceAndPairInputs H) (small : HoldsAbove H^[99 ^ 1] BoundedNonzeroSection) : HoldsAbove (jump2 (jump2 H)) UniformConeHeightBound := by
  have up : ∀ {P}, HoldsAbove G^[99 ^ 0] P → HoldsAbove H^[99 ^ 0] P := fun f _ h => f _ fun b => (le b).trans (h b)
  have la := up t.additionLawsExistIff
  have ce := up t.alg_of_size_finite_card_le2
  have ge := up t.generator
  have haMap := p.maps t.dual t.ext
  have sr := p.simple_root_log_derivative_bound p.restrict
  have sl := p.slice haMap (p.upperRay t.dual t.ext) p.auxiliaryValue2 (p.powerDegreeTowerBound haMap (p.frames t.extension6 t.dual p.exists_bounded_uniformizer_quotient))
    p.frameEstimate2 p.laurent p.scale (p.cone t.dual t.ext p.scale)
  have va := h₀.holds_above_succ_of_lift 0 fun _ h => p.values _ _ h (la.at h₀ 0)
  have cl := h₀.holds_above_succ_of_lift 0 fun _ h => p.clear _ _ h
  have pathValue := h₀.holds_above_succ_of_lift 0 fun _ h => p.subfield haMap _ _ h (la.at h₀ 0) (ge.at h₀ 0)
  have outSlot := h₀.holds_above_succ_of_lift 0 fun _ h => p.solutions _ _ h (la.at h₀ 0)
  have hRootHolds := h₀.holds_above_succ_of_lift 0 fun _ h => p.root _ _ h (la.at h₀ 0)
  have polyOfCoeffs := h₀.holds_above_succ_of_lift 1 fun _ h => p.unitEdge q.slot_optional_label_card_le _ _ h (cl.at h₀ 1) (va.at h₀ 1)
  have im := h₀.holds_above_succ_of_lift 1 fun _ h => p.hStep39 t.derivativeInput _ _ h (la.at h₀ 1) (va.at h₀ 1)
  have hActive := h₀.holds_above_succ_of_lift 1 fun _ h => p.integral sr _ _ h (la.at h₀ 1) (ge.at h₀ 1) (va.at h₀ 1)
  have fa := h₀.holds_above_succ_of_lift 1 fun _ h => p.assemble9 p.present q.slot_optional_label_card_le _ _ h (la.at h₀ 1) (va.at h₀ 1) (q.pair.at h₀ 1)
    (q.regular.at h₀ 1)
  have bounds_pull := h₀.holds_above_succ_of_lift 1 fun _ h => p.field t.dual t.ext p.placeAbove _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1)
  have rational_phase_finite_order := h₀.holds_above_succ_of_lift 1 fun _ h => p.forms2 _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1) (outSlot.at h₀ 1)
  have isFormula_set_eq := h₀.holds_above_succ_of_lift 1 fun _ h => p.choiceInput haMap p.scale sl _ _ h (la.at h₀ 1) (pathValue.at h₀ 1) (hRootHolds.at h₀ 1)
    (small.at h₀ 1)
  have ch := h₀.holds_above_succ_of_lift 1 fun _ h => p.choice haMap _ _ h (la.at h₀ 1) (va.at h₀ 1) (hRootHolds.at h₀ 1)
  have normExponent := h₀.holds_above_succ_of_lift 2 fun _ h => p.model p.scale _ _ h (la.at h₀ 2) (va.at h₀ 2) (bounds_pull.at h₀ 2) (rational_phase_finite_order.at h₀ 2)
  have sf := h₀.holds_above_succ_of_lift 2 fun _ h => p.scoreInput haMap p.restrict _ _ h (la.at h₀ 2) (va.at h₀ 2) (fa.at h₀ 2)
  have sc := h₀.holds_above_succ_of_lift 2 fun _ h => p.score q.slot_optional_label_card_le p.present _ _ h (va.at h₀ 2) (polyOfCoeffs.at h₀ 2)
    (p.placeLogSum _ (q.placeLogSum.at h₀ 2))
  have gp := h₀.holds_above_succ_of_lift 3 fun _ h => p.scoreData q.slot_optional_label_card_le _ _ h (la.at h₀ 3) (va.at h₀ 3) (im.at h₀ 3) (hActive.at h₀ 3)
    (sf.at h₀ 3)
  have localVectors := h₀.holds_above_succ_of_lift 4 fun _ h => p.periodBounds_simplify q.slot_optional_label_card_le haMap (p.weight_test_cost_bound q.hFacts q.not_dvd_different_of_not_mem q.comparisonData5 p.restrict) _ _ h
    (polyOfCoeffs.at h₀ 4) (fa.at h₀ 4) (gp.at h₀ 4) (sc.at h₀ 4)
  have mulHeight_le_exp := h₀.holds_above_succ_of_lift 5 fun _ h => p.heightInput3 q.slot_optional_label_card_le q.hFacts _ _ h (la.at h₀ 5) (ce.at h₀ 5) (va.at h₀ 5)
    (isFormula_set_eq.at h₀ 5) (ch.at h₀ 5) (localVectors.at h₀ 5)
  intro G' h
  refine p.height q.hFacts (p.initialData9 q.hFacts p.scale p.restrict sr) (p.intermediateData3 q.slot_optional_label_card_le q.hFacts p.scale p.restrict)
    _ _ h₀.jump2 (fun g N F _ _ y hN => ?_) (normExponent _ (h₀.iterate_le_of_le_ninety_nine (by norm_num))) (mulHeight_le_exp _ (h₀.iterate_le_of_le_ninety_nine (by norm_num)))
  obtain ⟨s, n, T, a, b, c, d⟩ := p.free _ h₀.jump2 g N F y hN
  exact ⟨s, n, T, a, b, c.trans (h g), d⟩

end ArithmeticCore.MilnorWood2.Cone
