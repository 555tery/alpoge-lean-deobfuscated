/- Reading edition
Packages prerequisite and preliminary bundles, proves two-jump atlas coordinate and sharp
or uniform height bounds, deduces the computable explicit atlas inequalities, and
assembles five concluding theorems.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Vojta.T.TopLevelAssemblyOfImportedInputs

@[expose] public section

namespace ArithmeticCore.Complete2
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2

structure CountingPrerequisites : Prop where
  wedge : WedgeSumCollapse
  evaluation : DetPairingExists
  basis : DerivationBasisExists
  primal : ExistsIntegralPrimitiveElement
  dual : LogJacobianBounds.DualDerivationsExist2
  alg_of_size_finite_card_le2 : HeightTransfer2.AlgebraicSizeCountReduction
  transfer : HeightTransfer2.AbsoluteValueTransferReduction
  sections : Lang2.CoordinateHeightReduction2
  hRegular41 : GrowthAmplificationComputable

structure Preliminaries : Prop where
  localData14 : ProductDerivValuationBound
  localModel : FormallySmoothDerivationExtend
  localCoordinates : ExtendDerivationAdicCompletion
  localBasis : ExtendDominatingValuation
  frameData3 : SelectUnitJacobianSubframe
  localFrame : LocalFrameReduction
  centre : ValuativeCenterExists
  exists_regular_denominator : RegularFractionOnAffine
  embedCoordVars : AffineCoordinatesExist
  fieldData3 : ClosedCenterDominating
  transcendenceBasis : LocalDiffBasisOfFractions
  parameters : ClosedPointParametersExist
  rank : KaehlerRankEqDim
  slotData : AffineNormalCrossingReduction
  slotLabels2 : AffineCanonicalFormReduction
  slot_optional_label_card_le : ProductFormulaProperties
  familyData2 : ValuationTransferReduction
  placeLogSum : PairInequalityTransfer
  genericData : LogJacobianWitnessAssembly
  genericFiber : TruncatedLogJacobianTransfer
  genericCoordinates : ParameterHeightAssembly
  genericPoint : PointSpecializationTransfer
  basis6 : AtlasLogDerivFrameReduction
  dualBasis : DualDerivationBasisReduction
  dualData : SmallPointBoundAssembly
  diagonal_specialization : AtlasInequalityTransfer
  linearSystemData : TranscendenceDenominatorExists
  linearSystemSpec : TraceIsBoundedPolynomial
  linearSystem : BoundedFunctionsDimReduction
  atlas : FiniteAtlasExistenceReduction
  atlasData : BigByReduction
  adjoin_bounded_values : AdjoinBoundedReduction
  modelData2 : AffinePartitionOfUnity
  local_weil_equation_bound : LocalWeilBoundReduction
  placeData3 : WeilFiniteSupportReduction
  placeExtension : GenericProperClosedFacts
  placesOver : PlacesOverFiniteSetBound
  residueData3 : AtlasMainInequalityReduction
  bounded_degree_height_conclusions : MainInequalityConsequencesReduction

theorem two_jump_atlas_bounds (k : CountingPrerequisites) (s : Preliminaries) {G : ℕ → ℕ} (h₀ : Good G) (jump_iterate_property : HoldsAbove G WeakArithmeticEstimates) :
    AtlasCoordinateBound (jump2 (jump2 G)) ∧ UniformAtlasInequality (jump2 (jump2 G)) ∧
      (HoldsAbove G Compatibility.AdmissiblePairPlaceSumBound → SharpAtlasInequality (jump2 (jump2 G))) := by
  have basis := s.transcendenceBasis s.exists_regular_denominator
  have frame := s.slotData (s.localFrame s.localData14 s.localModel s.localCoordinates
    s.localBasis s.frameData3) s.fieldData3 basis s.parameters s.rank k.wedge
  have cr : HoldsAbove (jump2 G)^[99 ^ 0] AtlasLogDerivFrame := h₀.holds_above_jump_of_iterated_lift fun _ h =>
    s.basis6 frame s.rank k.evaluation _ _ h (jump_iterate_property _ fun _ => le_rfl).height_bounds_of_growth_lift.1
  have up : ∀ {P}, HoldsAbove G P → HoldsAbove (jump2 G)^[99 ^ 0] P := fun h _ h' => h _ fun b => (h₀.le_jump b).trans (h' b)
  have hTLeL := up jump_iterate_property
  have h₁ := h₀.jump2
  generalize jump2 G = H at cr up hTLeL h₁
  have additionLawsExistIff : ∀ i, Size2.BoxEstimates H^[99 ^ i] := fun i => (hTLeL.at h₁ i (Nat.zero_le i)).height_bounds_of_growth_lift.1
  have ce := h₁.holds_above_succ_of_lift 0 fun _ h => k.alg_of_size_finite_card_le2 _ _ h
  have shiftedTeich := h₁.holds_above_succ_of_lift 0 fun _ h => k.transfer _ _ h (additionLawsExistIff 0) (hTLeL.at h₁ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.1
  have hs := h₁.holds_above_succ_of_lift 0 fun _ h =>
    k.sections _ _ h (additionLawsExistIff 0) (hTLeL.at h₁ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (hTLeL.at h₁ 0).hSections5
  have gp := h₁.holds_above_succ_of_lift 0 fun _ h => s.genericPoint _ _ h (additionLawsExistIff 0)
  have pt := h₁.holds_above_succ_of_lift 1 fun _ h => s.familyData2 s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (shiftedTeich.at h₁ 1)
  have encodedMonomial := h₁.holds_above_succ_of_lift 1 fun _ h => (s.placeLogSum s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (ce.at h₁ 1)).2 (hTLeL.at h₁ 1).firstStep2
  have fa := h₁.holds_above_succ_of_lift 2 fun _ h => s.genericData s.slot_optional_label_card_le _ _ h (additionLawsExistIff 2) (ce.at h₁ 2) (pt.at h₁ 2)
  have ua := h₁.holds_above_succ_of_lift 2 fun _ h => s.genericFiber s.slot_optional_label_card_le _ _ h (additionLawsExistIff 2) (pt.at h₁ 2)
  have hb := h₁.holds_above_succ_of_lift 2 fun _ h => s.genericCoordinates s.slot_optional_label_card_le _ _ h (additionLawsExistIff 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have quarterMin := h₁.holds_above_succ_of_lift 2 fun _ h => s.dualData s.slot_optional_label_card_le s.centre _ _ h (additionLawsExistIff 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := s.diagonal_specialization s.slot_optional_label_card_le (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.slotLabels2 s.fieldData3 basis k.wedge) _ _ (h₁.lift_of_iterate_bound 3 (h₁.iterate_le_of_le_ninety_nine (by norm_num))) (additionLawsExistIff 3)
    (gp.at h₁ 3) (quarterMin.at h₁ 3) (cr.at h₁ 3) (fa.at h₁ 3) (ua.at h₁ 3) (hb.at h₁ 3)
  refine ⟨quarterMin _ (h₁.iterate_le_of_le_ninety_nine (by norm_num)), top.2 (encodedMonomial.at h₁ 3), fun sharp_inequalities_and_all_degrees => top.1 ?_⟩
  exact (h₁.holds_above_succ_of_lift 1 fun _ h => (s.placeLogSum s.slot_optional_label_card_le _ _ h (additionLawsExistIff 1) (ce.at h₁ 1)).1 ((up sharp_inequalities_and_all_degrees).at h₁ 1)).at h₁ 3

theorem explicit_atlas_bounds_holds (k : CountingPrerequisites) (s : Preliminaries) (w : WeakExplicitBoundStatement) (e : StrongExplicitBoundStatement) : ExplicitInequalities2 := by
  have two : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[2] G = f (f G) := fun _ _ => rfl
  have a := two_jump_atlas_bounds k s w.1 w.2.2
  have b := two_jump_atlas_bounds k s e.1 fun _ h => (e.2.2 _ h).weak
  unfold ExplicitInequalities2 heightThreshold5 weakAckermannBound
  rw [two, two]
  exact ⟨⟨k.hRegular41 _ (k.hRegular41 _ e.2.1), b.2.2 fun _ h => (e.2.2 _ h).firstStep2⟩,
    k.hRegular41 _ (k.hRegular41 _ w.2.1), a.2.1, a.1⟩

theorem main_consequences_of_atlas_bounds (k : CountingPrerequisites) (s : Preliminaries) (h : ExplicitInequalities2) :
    boundedDegreeLocalHeightBound ∧ uniformExceptionalLocalHeightBound ∧ boundedDegreeProximityBound ∧ boundedDegreeTruncatedCountBound ∧ fixedFieldProximityBound := by
  have atlas := s.atlas k.primal s.embedCoordVars s.exists_regular_denominator (s.transcendenceBasis s.exists_regular_denominator)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.adjoin_bounded_values s.slot_optional_label_card_le
  have of := s.residueData3 s.slot_optional_label_card_le atlas
    (s.atlasData (s.linearSystem s.linearSystemData s.linearSystemSpec) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.local_weil_equation_bound s.slot_optional_label_card_le poly s.modelData2) s.placeExtension _ h.2.2.2
  have pr := s.bounded_degree_height_conclusions s.slot_optional_label_card_le (s.placeData3 s.slot_optional_label_card_le) s.placeExtension (s.placesOver s.slot_optional_label_card_le)
  have sharp_inequalities_and_all_degrees := (of _).1 h.1.2
  have weak := (of _).2 h.2.2.1
  exact ⟨sharp_inequalities_and_all_degrees, weak, (pr.1 sharp_inequalities_and_all_degrees).1, (pr.1 sharp_inequalities_and_all_degrees).2, pr.2 weak⟩

end ArithmeticCore.Complete2
