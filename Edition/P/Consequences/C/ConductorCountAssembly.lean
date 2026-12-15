/- Reading edition
Chains the component estimates into the main count, then a uniform bound, a conductor
count, an asymptotic statement, and finally the positive-density conclusion under the
stated hypotheses.
-/

module
public import P.Consequences.S.SieveEulerProductSpecifications
public import P.Consequences.T.TateReductionAndConductorSpecifications
public import P.Consequences.C.CorollaryReductionSteps

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open StatementData ArithmeticResults.DiscriminantCounting

theorem main_count_of_components {C₁ C₂ : ℕ → ℕ} (h₁ : LargeHeightCountFamily C₁)
    (h₂ : ConductorCountFamily C₂) (hProj7 : ZeroCoefficientCountBound) (hSupportInput2 : DistinctPrimePowerBound)
        (truncatedSupportFiber : TruncatedLatticeFiniteness)
    (hErrorCard : DiscriminantFactorizationIdentities) (hAssume : PointwiseSieveTruncationBound) (hSieveEstimate :
        FixedIndexSieveSumEstimate)
    (hReduced : SieveTailPrimitiveReduction) (hTailContraction : LargeQuotientCountFromPairBounds) (hPathInput :
        TailCountFromPrimitiveReduction) (hTailWeight : TailWeightFromPrimitiveReduction)
    (hCount4 : TruncatedCountFromSieveBounds) : TruncatedConductorCountEstimate C₁ C₂ :=
  hCount4 hAssume hSieveEstimate truncatedSupportFiber (hTailWeight hReduced hSupportInput2) C₁ C₂
    (hPathInput hReduced C₁ C₂ (hTailContraction hErrorCard hProj7 C₁ C₂ h₁ h₂))

theorem uniform_count_bound_assembly (h₁ : ExplicitLargeHeightCountReduction) (h₂ : ExplicitConductorCountReduction)
    (hUnfoldBound : ∀ C₁ C₂, LargeHeightCountFamily C₁ → ConductorCountFamily C₂ → TruncatedConductorCountEstimate C₁ C₂)
    (hProj7 : ZeroCoefficientCountBound) (hCases4 : DiscriminantVolumeScaling) (hCoeff : EulerProductApproximation)
        (hCut : LargeACountFromAxisAndTailBounds)
    (hCount4 : CountEstimateFromEulerProduct) : ConditionalModelCountFamily :=
  fun K C hK hC => hCount4 hCoeff hCases4 _ _ (h₂ K C hK hC) (hCut hProj7 _ (h₁ K C hK hC))
    (hUnfoldBound _ _ (h₁ K C hK hC) (h₂ K C hK hC))

theorem conductor_count_bound (h : ConditionalModelCountFamily)
    (hDeltaBound8 : IsStableAtTwoAndThree shortLocalConductorExponent) (hImageAux6 : ConductorBoundedClassBijection) :
    ConditionalClassCountFamily := by
  intro K C hK hC n X hX
  obtain ⟨hfin, hb⟩ := h K C hK hC shortLocalConductorExponent hDeltaBound8 n X hX
  have himage := (hImageAux6 X).image_eq
  refine ⟨himage ▸ hfin.image _, ?_⟩
  rw [← himage, (hImageAux6 X).injOn.ncard_image]
  exact hb

theorem asymptotic_of_conductor_bound (h : ConditionalClassCountFamily) : ConditionalClassCountPowerSaving := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := abc_family_of_abc hA
  obtain ⟨C, hC⟩ := count_family_of_hypothesis hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨explicitCountingErrorBound (largeHeightCountConstant K C) (augmentedCountingBound (largeHeightCountConstant K C)) n,
      fun X hX => ?_⟩
  obtain ⟨hfin, hb⟩ := h K C hK hC n X hX
  refine ⟨hfin, hb.trans ?_⟩
  gcongr

theorem positive_density_conclusion (h : ConditionalClassCountPowerSaving) (hPos : EulerProductConvergenceAndPositivity)
    (hDeltaBound8 : IsStableAtTwoAndThree shortLocalConductorExponent) (hContradiction : CountConclusionFromPositiveConstant) :
    ConditionalClassCountAsymptotic :=
  fun hA hC => hContradiction (hPos shortLocalConductorExponent hDeltaBound8).2 (h hA hC)

end ArithmeticResults.ConductorCount2
