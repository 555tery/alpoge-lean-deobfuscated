/- Reading edition
Packages quantitative inputs, auxiliary parameter estimates, and arithmetic lattice
estimates as structures, and combines them to obtain auxiliary forms and uniform height
count consequences under iterated jump growth.
-/

import P.GeometricBounds.P.PeriodAndDivisorialBoundInterfaces

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

structure QuantitativeInputs (G : ℕ → ℕ) : Prop where
  good : Good G
  pole : LogJacobianBounds.PoleValuationExistence
  dual : LogJacobianBounds.DualDerivationsExist2
  ext : LogJacobianBounds.DerivationBasisExtensionality
  auxEstimate : Complete2.IdealSheafHeightBounds.DivisorialPoleValuationExists
  firstInput3 : CoordinateValuationProps
  extension6 : DivisorialDerivationGrowth
  derivativeInput : DerivationDetCriterion
  unitDrop : DerivativeUnitDrop
  conductor : DerivativeClearsIntegralElements
  lift : charZeroPolynomialStatement
  etale : JacobianStatement
  count : importedCharts.TruncatedCountProperties
  additionLawsExistIff : HoldsAbove G^[99 ^ 0] Size2.BoxEstimates
  alg_of_size_finite_card_le2 : HoldsAbove G^[99 ^ 0] BoundedAlgebraicElementCount
  reduceSubspacePreservingImage : HoldsAbove G^[99 ^ 0] Size2.IntegralNormalization2
  generator : HoldsAbove G^[99 ^ 0] BoundedGeneratorExistence
  absorb_shift : HoldsAbove G^[99 ^ 0] ScalarExtensionEquiv
  bounded_images_form_sublattice : HoldsAbove G^[99 ^ 0] BoundedTensorSublattice
  logDeriv6 : HoldsAbove (jump2 G)^[99 ^ 0] HeightTransfer2.AlgebraicDerivativeGrowthBound
  model : HoldsAbove (jump2 G)^[99 ^ 0] EffectiveDerivationBounds.TranscendenceBasisModel

structure AuxiliaryParameterEstimates : Prop where
  divisorData : DeriveLogJacBoundsAtCoordPlaces
  roundData : DeriveResidueIndepSubset
  dualExtension : DeriveUniformizerLogJacBound
  power : DerivePowerLiftToUnitBound
  conductor2 : DeriveGoodDiscriminantExists
  denominator : BoundedIntegralDenominatorReduction
  poleLift : DeriveIntegralSpanExists
  extension3 : DeriveFormSpaceSpanExists
  generator3 : DivisorialWitnessFromDerivations
  pole2 : DeriveBoundedDivisorialLift
  cut : DeriveLinearRelationCutout
  height3 : DeriveNonDivisorialSeparation
  round : UnitHeightStep
  initial3 : DeriveApproxUnitBoundOrSep
  step : BoundedSpanReductionOfLift
  shrink : DeriveBoundedApproxDescent
  leftInput2 : DeriveAuxiliaryFormExists
  rightInput2 : AuxiliaryFormPeriodReduction
  sectionFamily_exists : TowerHeightBound
  growthData2 : NormalizedTupleExists
  points : UniformBoundFromDegreeForm
  pointBound : NormalizedBoundFromPolylogForm

structure Preliminaries : Prop where
  size : IntegerPolynomialSizeBounds2
  coefficientBound2 : VandermondePairBound
  shearMatrix : BinaryFormShearReduction
  divisors : DifferenceHeightToRootsHeight
  integers : DifferenceHeightToIntegerRadical
  complex : RootsHeightToScaledRootDifference
  degreeBound5 : ScaledDifferenceToRootSeparation
  monic : RootSeparationToMonicSeparation
  secondInput : RootSeparationToRationalApproximation
  discriminantTransform : RootSeparationToBinaryFormValues
  pointInput : BinaryFormValuesToThueBound
  canonical : RootsHeightToSuperellipticRoots
  powers : ThueBoundToSuperellipticPoints

variable {G : ℕ → ℕ}

theorem auxiliary_form_exists_of_inputs (t : QuantitativeInputs G) (p : AuxiliaryParameterEstimates) (forms2 : LogWronskianValuationBound) :
    HoldsAbove (jump2 (jump2 (jump2 (jump2 G))))^[99 ^ 1] BoundedAuxiliaryFormExists := by
  have h₀ := t.good
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  have h₃ := h₂.jump2
  have h₄ := h₃.jump2
  have pl := p.divisorData t.firstInput3 t.extension6 t.derivativeInput
  have ul := h₀.holds_above_succ_of_lift 0 fun _ h => p.conductor2 t.conductor _ _ h (t.additionLawsExistIff.at h₀ 0) (t.generator.at h₀ 0)
  have hOrderAux := h₀.holds_above_succ_of_lift 0 fun _ h => p.poleLift t.pole _ _ h (t.additionLawsExistIff.at h₀ 0) (t.generator.at h₀ 0)
  have fs := h₀.holds_above_succ_of_lift 1 fun _ h =>
    p.extension3 pl _ _ h (t.additionLawsExistIff.at h₀ 1) (p.denominator t.pole pl _ (ul.at h₀ 1)) (hOrderAux.at h₀ 1)
  have hAdmissible4 := h₀.holds_above_succ_of_lift 0 fun _ h => p.cut _ _ h (t.additionLawsExistIff.at h₀ 0)
  have isAscending := h₀.holds_above_succ_of_lift 0 fun _ h => p.round t.derivativeInput (p.roundData t.unitDrop) _ _ h (t.additionLawsExistIff.at h₀ 0)
    (t.absorb_shift.at h₀ 0) (t.bounded_images_form_sublattice.at h₀ 0)
  have l₁ := t.additionLawsExistIff.next h₀
  have sf := h₁.holds_above_succ_of_lift 0 fun _ h => p.generator3 t.dual t.ext t.auxEstimate _ _ h (l₁.at h₁ 0)
    ((t.alg_of_size_finite_card_le2.next h₀).at h₁ 0) (t.logDeriv6.at h₁ 0) (t.model.at h₁ 0)
  have lw := h₁.holds_above_succ_of_lift 1 fun _ h => p.height3 _ _ h (l₁.at h₁ 1) ((t.alg_of_size_finite_card_le2.next h₀).at h₁ 1) (sf.at h₁ 1)
    (p.pole2 t.pole _ ((t.reduceSubspacePreservingImage.next h₀).at h₁ 1))
  have rw := h₁.holds_above_jump_of_iterated_lift fun _ h => p.initial3 _ _ h ((isAscending.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.holds_above_succ_of_lift 0 fun _ h => p.step _ _ h (l₂.at h₂ 0) (((hAdmissible4.next h₀).next h₁).at h₂ 0)
    ((lw.next h₁).at h₂ 0) (rw.at h₂ 0)
  have sh := h₃.holds_above_jump_of_iterated_lift fun _ h => p.shrink _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.holds_above_succ_of_lift 0 fun _ h => p.leftInput2 forms2 (p.power (p.dualExtension t.extension6 t.dual t.ext)) _ _ h
    (((l₂.next h₂).next h₃).at h₄ 0) (((((fs.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (sh.at h₄ 0)

theorem uniform_count_consequences_of_inputs (t : QuantitativeInputs G) (p : AuxiliaryParameterEstimates) (hFacts : ArithmeticModel.FinitePlaceFacts) {G₀ H : ℕ → ℕ} (h₀ : Good H)
    (hDomination : ∀ b, G₀ b ≤ H b) (le : ∀ b, G b ≤ H b) (small : HoldsAbove H^[99 ^ 1] BoundedAuxiliaryFormExists) :
    (ProofSteps.chartBoundsStatement G₀ → HoldsAbove (jump2 (jump2 H))^[99 ^ 1] (UniformBoundsAtReciprocalSucc UniformDifferenceHeightBound)) ∧
      (LogarithmicPeriodBounds G₀ → HoldsAbove (jump2 (jump2 H))^[99 ^ 1] (UniformBoundsAtReciprocalSucc fun d _ => NormalizedDifferenceHeightBound d)) := by
  have h₁ := h₀.jump2
  have additionLawsExistIff : HoldsAbove H^[99 ^ 0] Size2.BoxEstimates := fun _ h => t.additionLawsExistIff _ fun b => (le b).trans (h b)
  have algebraic_coord := p.rightInput2 t.count hFacts G₀ _ _ (fun b => (hDomination b).trans (h₀.projective_bound_le_discr_factor (Nat.zero_le 1) b))
    (h₀.lift_of_iterate_bound 1 (h₀.iterate_le_of_le_ninety_nine (by norm_num))) (additionLawsExistIff.at h₀ 1) (small.at h₀ 1)
  have de := p.sectionFamily_exists t.lift t.etale t.dual t.ext _ h₁ ((additionLawsExistIff.next h₀).at h₁ 0)
  exact ⟨fun v => h₁.jump2.holds_above_succ_of_lift 0 fun _ h => p.points hFacts p.growthData2 _ _ _ h₁ h de (algebraic_coord.1 v),
    fun v => h₁.jump2.holds_above_succ_of_lift 0 fun _ h => p.pointBound hFacts p.growthData2 _ _ _ h₁ h de (algebraic_coord.2 v)⟩

theorem arithmetic_consequence_after_jump (s : Preliminaries) (localPairScore : Curves2.pairScoreBounds) (lower : Curves2.badPlaceSumBound) (h₀ : Good G)
    (hPointHolds : HoldsAbove G^[99 ^ 1] (UniformBoundsAtReciprocalSucc UniformDifferenceHeightBound)) : HoldsAbove (jump2 G) (UniformBoundsAtReciprocalSucc AllUniformBounds) := by
  have up : ∀ {P Q} (i : ℕ), UniformBoundTransfer P Q → HoldsAbove G^[99 ^ i] (UniformBoundsAtReciprocalSucc P) → HoldsAbove G^[99 ^ (i + 1)] (UniformBoundsAtReciprocalSucc Q) :=
    fun i y f => h₀.holds_above_succ_of_lift i fun _ h => y _ _ h (f.at h₀ i le_rfl)
  have detInvWeight := up 1 s.divisors hPointHolds
  have complexDimension2 := up 3 s.degreeBound5 (up 2 s.complex detInvWeight)
  have total_degree_aeval_le_sq := up 4 (s.discriminantTransform s.size s.coefficientBound2) complexDimension2
  have exceptionRateNNReal := up 5 (s.pointInput s.size s.shearMatrix) total_degree_aeval_le_sq
  intro G' h g d hd
  exact ⟨hPointHolds.next h₀ (by norm_num) G' h g d hd, detInvWeight.next h₀ (by norm_num) G' h g d hd,
    (up 1 s.integers hPointHolds).next h₀ (by norm_num) G' h g d hd, complexDimension2.next h₀ (by norm_num) G' h g d hd,
    (up 4 s.monic complexDimension2).next h₀ (by norm_num) G' h g d hd, (up 4 (s.secondInput s.size) complexDimension2).next h₀ (by norm_num) G' h g d hd,
    (up 2 (s.canonical localPairScore lower) detInvWeight).next h₀ (by norm_num) G' h g d hd, fun h₃ =>
      ⟨total_degree_aeval_le_sq.next h₀ (by norm_num) G' h g d hd h₃, exceptionRateNNReal.next h₀ (by norm_num) G' h g d hd h₃,
        (up 6 s.powers exceptionRateNNReal).next h₀ (by norm_num) G' h g d hd h₃⟩⟩

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
