/- Reading edition
Combines estimates at successive growth levels to derive conditional polynomial rigidity,
orbit prime bounds and geometric conclusions for planar rational distance sets.
-/

module
public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
public import P.Consequences.R.RationalDistanceHeightReductions

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module ArithmeticCore.V.Vojta

def HoldsForAllHigherIterates (G : ℕ → ℕ) (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ j, k ≤ j → P (growthIterate G j)

variable {G : ℕ → ℕ}

theorem lift_between_iterated_jumps (hG : Good G) {i j : ℕ} (hij : i < j) :
    Lift (growthIterate G i) (growthIterate G j) :=
  hG.lift_of_iterate_bound i (hG.projective_bound_le_discr_factor hij)

theorem le_growth_iterate6 (hG : Good G) (j b : ℕ) : G b ≤ growthIterate G j b :=
  hG.projective_bound_le_discr_factor (Nat.zero_le j) b

theorem HoldsForAllHigherIterates.exists_power_series_correction (hG : Good G) (k : ℕ) {P : (ℕ → ℕ) → Prop}
    (h : ∀ G', Lift (growthIterate G k) G' → P G') : HoldsForAllHigherIterates G (k + 1) P :=
  fun _ hj => h _ (lift_between_iterated_jumps hG hj)

theorem powerful_obstruction_above_four (h₁ : AuxiliaryDiscrReduction) (h₂ : RootHeightFromAuxiliaryDiscr) (h₃ :
    MahlerBoundFromRootHeights)
    (h₄ : PowerfulObstructionFromMahler) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : NormalizedDiscriminantPolyBound C) :
    HoldsForAllHigherIterates (uniformParameterBound C) 4 PrimitivePowerfulValueObstruction := by
  have hG := envelope_is_growth_function C
  have a₀ := uniform_bound_of_normalized_discr hC (le_growth_iterate6 hG 0)
  have a₁ := h₁ _ _ (lift_between_iterated_jumps hG (by norm_num : 0 < 1)) a₀
  have a₂ := h₂ _ _ (lift_between_iterated_jumps hG (by norm_num : 1 < 2)) a₁
  have a₃ := h₃ _ _ (lift_between_iterated_jumps hG (by norm_num : 2 < 3)) a₂
  exact HoldsForAllHigherIterates.exists_power_series_correction hG 3 fun _ h => h₄ _ _ h a₃

theorem polynomial_rigidity_of_discr_bound (h₁ : AuxiliaryDiscrReduction) (h₂ : RootHeightFromAuxiliaryDiscr)
    (h₃ : MahlerBoundFromRootHeights)
    (h₄ : PowerfulObstructionFromMahler) (h₅ : PowerfulAndSquareSequenceReduction) (h₆ : MonicPowerRigidityReduction)
    (h₇ : SquareValueObstructionReduction) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : NormalizedDiscriminantPolyBound C) :
    (MonicPowerfulValueObstruction (polynomialRigidityBound C) ∧ EventualConsecutiveSquares (polynomialRigidityBound C 2)) ∧
      MonicPowerValueRigidity (polynomialRigidityBound C) ∧
        SeparableSquareValueObstruction (polynomialRigidityBound C) ∧ CubicSquareProgressionObstruction (polynomialRigidityBound C 3) :=
  have h := powerful_obstruction_above_four h₁ h₂ h₃ h₄ hC
  ⟨h₅ _ (h 5 (by norm_num)), h₆ _ (h 5 (by norm_num)),
    h₇ _ _ (lift_between_iterated_jumps (envelope_is_growth_function C) (by norm_num : 4 < 5)) (h 4 le_rfl)⟩

def ArithmeticHeightEstimates2 (G : ℕ → ℕ) : Prop :=
  BoundedDegreeBezoutSolutions G ∧ BoundedCoprimeBezout G ∧ PolynomialQuotientHeightBound G ∧ MonicDivisorHeightBound G ∧
      BoundedIntegralMinpolyMultiple G ∧
    BoundedSeparableIntegerMultiple G ∧ BoundedHeightCount2 G ∧ BivariateSubstitutionBound G

theorem arithmetic_estimates_above_two (hBase35 : RootHeightBound3) (hBaseAux8 : LinearSystemSolutionHeightBound2)
    (hPreliminaryStep : RootProductCoefficientHeightBound)
    (hBaseTransfer2 : BezoutFromLinearSystems) (hPairStep : BezoutAndQuotientReduction)
    (hBaseStep7 : MonicDivisorHeightReduction)
    (hInitialStep4 : IntegralMinpolyMultipleLift) (hLiftAux25 : SeparableIntegerMultipleReduction)
    (hGrowthAux16 : BoundedHeightCountReduction)
    (hLiftGrowth : BivariateSubstitutionLift) (hG : Good G) : HoldsForAllHigherIterates G 2 ArithmeticHeightEstimates2 := by
  have l := lift_between_iterated_jumps hG (by norm_num : 0 < 1)
  refine HoldsForAllHigherIterates.exists_power_series_correction hG 1 fun G' h => ?_
  have hc := hPairStep _ _ h (hBaseTransfer2 _ _ l hBaseAux8)
  exact ⟨hBaseTransfer2 _ _ h hBaseAux8, hc.1, hc.2, hBaseStep7 _ _ h hBase35
    hPreliminaryStep, hInitialStep4 _ _ h, hLiftAux25 _ _ h hBase35
      (hInitialStep4 _ _ l),
    hGrowthAux16 _ _ h (hInitialStep4 _ _ l), hLiftGrowth _ _ h⟩

theorem polynomial_gap_above_three (hReductionAux8 : PolynomialEvaluationHeightBound3) (hBase35 : RootHeightBound3)
    (hConclusionStep : PolynomialGapFromIntegerGap)
    (hG : Good G) (hT : HoldsForAllHigherIterates G 2 ArithmeticHeightEstimates2) {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : finrank ℚ F ≤ g) (hL : UniformFixedFieldGapBound F (growthIterate G 2) g) :
    HoldsForAllHigherIterates G 3 fun G' => NumberFieldPolynomialGapBound F G' g :=
  have h := hT 2 le_rfl
  HoldsForAllHigherIterates.exists_power_series_correction hG 2 fun _ l => hConclusionStep _ _ l hReductionAux8 hBase35 h.2.2.2.2.2.1
    h.2.2.1 F g hF hL

def OrbitHeightAndPrimeEstimates (G : ℕ → ℕ) : Prop := OrbitHeightGrowthBound G ∧ NewFactorPrimeTransfer G ∧ SimplePrimeTransfer G

theorem orbit_estimates_above_five (hBaseStep6 : BoundedNonunitPrimeSupport) (hStepAux25 : BivariateFamilyHeightBound)
    (hLiftGrowth : BivariateSubstitutionLift)
    (hInitial18 : DehomogenizationHeightBound) (hThirdStep4 : HomogeneousBezoutReduction) (hFourthStep2 : HeightLowerBoundFromBezout)
    (hGrowthTransfer3 : OrbitGrowthFromHeightAndCount)
    (hLiftTransfer : DehomogenizedTargetNonzero) (hInductionStep5 : IterateHeightFromSubstitution) (hJumpAux :
        NewFactorPrimeTransferReduction)
    (hJumpStep : SimplePrimeTransferReduction)
    (hG : Good G) (hT : HoldsForAllHigherIterates (jump2 (jump2 G)) 2 ArithmeticHeightEstimates2) :
    HoldsForAllHigherIterates (jump2 (jump2 G)) 5 OrbitHeightAndPrimeEstimates := by
  have hIndexJ := hG.jump2.jump2
  have hc : BivariateSubstitutionBound (jump2 G) := hLiftGrowth G _ (IteratedLift.lift (i := 0) ⟨hG, fun _ => le_rfl⟩)
  have hi := hInductionStep5 (jump2 G) _ ⟨hG.jump2, le_growth_iterate6 hIndexJ 4⟩ hInitial18 hc
  have a₃ := hThirdStep4 _ _ (lift_between_iterated_jumps hIndexJ (by norm_num : 2 < 3)) hInitial18
    (hT 2 le_rfl).1
  have a₄ := hFourthStep2 _ _ (lift_between_iterated_jumps hIndexJ (by norm_num : 3 < 4)) hStepAux25 a₃
  obtain ⟨-, hb, hq, hd, -, -, hp, -⟩ := hT 4 (by norm_num)
  exact HoldsForAllHigherIterates.exists_power_series_correction hIndexJ 4 fun _ l =>
    ⟨hGrowthTransfer3 _ _ l a₄ hp, hJumpAux _ _ l hBaseStep6 hLiftTransfer hi hd hb hq,
      hJumpStep _ _ l hBaseStep6 hLiftTransfer hi hd hb hq⟩

theorem orbit_prime_bounds_of_fixed_gap (hReductionAux8 : PolynomialEvaluationHeightBound3) (hBase35 : RootHeightBound3)
    (hConclusionStep : PolynomialGapFromIntegerGap)
    (hInputGrowth : EarlierOrbitPrimeSupportBound) (hInputBound4 : NewFactorDegreeFiveExists)
    (hInputLift : EightAffinePreimagesExist)
    (hInputTransfer : CoprimeNewFactorFromPreimages) (hReduction36 : PrimeSumBoundsFromPolynomialGap)
    (hOutputStep : PrimitivePrimeBoundReduction)
    (hOutputTransfer : SimplePrimitivePrimeBoundReduction) {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hT : HoldsForAllHigherIterates (jump2 (jump2 (uniformParameterBound A))) 2 ArithmeticHeightEstimates2)
    (hO : HoldsForAllHigherIterates (jump2 (jump2 (uniformParameterBound A))) 5 OrbitHeightAndPrimeEstimates)
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hF : finrank ℚ F ≤ g)
    (hL : UniformFixedFieldGapBound F (growthIterate (jump2 (jump2 (uniformParameterBound A))) 2) g) :
    EventualPrimitivePrimeBound F g (orbitPrimeThreshold A g) ∧ EventualSimplePrimitivePrimeBound F g (orbitPrimeThreshold A g) := by
  have hIndexJ := (envelope_is_growth_function A).jump2.jump2
  have hr := hReduction36 _ _ (lift_between_iterated_jumps hIndexJ (by norm_num : 3 < 5)) hReductionAux8 F g
    (polynomial_gap_above_three hReductionAux8 hBase35 hConclusionStep hIndexJ hT hF hL 3 le_rfl)
  obtain ⟨he, hl, ho⟩ := hO 5 le_rfl
  have l := lift_between_iterated_jumps hIndexJ (by norm_num : 5 < 9)
  exact ⟨hOutputStep _ _ l hBase35 hInputGrowth hInputBound4 he hl g F hF hr,
    hOutputTransfer _ _ l hBase35 hInputGrowth hInputLift hInputTransfer he
      hl ho g F hF hr⟩

theorem envelope_le_iterated_double_jump (A : ℕ → ℕ → ℕ → ℕ → ℕ) (j b : ℕ) :
    uniformParameterBound A b ≤ growthIterate (jump2 (jump2 (uniformParameterBound A))) j b :=
  have hG := envelope_is_growth_function A
  ((hG.le_jump b).trans (hG.jump2.le_jump b)).trans (le_growth_iterate6 hG.jump2.jump2 j b)

theorem radical_consequences_above_four (hInitial17 : RationalCastHeightComparison) (hBase35 : RootHeightBound3)
    (hFirstStep6 : RootHeightBoundReduction)
    (hSecondStep5 : RealPointBoundReduction) (hPairInput5 : TwoAnchorDistanceReduction)
    (hGrowthStep5 : LineBoundFromRealAxis)
    (hAbsSumStep : CircleBoundFromLine) (hG : Good G) (hR : UniformHomogeneousRadicalBound (growthIterate G 0)) :
    HoldsForAllHigherIterates G 4 fun G' => ComplexLineDistanceBound G' ∧ ComplexCircleDistanceBound G' := by
  have a₁ := hFirstStep6 _ _ (lift_between_iterated_jumps hG (by norm_num : 0 < 1)) hBase35
    hInitial17 hR
  have a₂ := hSecondStep5 _ _ (lift_between_iterated_jumps hG (by norm_num : 1 < 2)) a₁
  have l := lift_between_iterated_jumps hG (by norm_num : 2 < 3)
  intro j hj
  exact ⟨hGrowthStep5 _ _ (lift_between_iterated_jumps hG (by omega)) a₂,
    hAbsSumStep _ _ (lift_between_iterated_jumps hG hj) (hPairInput5 _ _ l)
      (hGrowthStep5 _ _ l a₂)⟩

theorem geometric_reduction_above_eight (hReductionAux8 : PolynomialEvaluationHeightBound3)
    (hInitial17 : RationalCastHeightComparison)
    (hBase35 : RootHeightBound3) (hBaseStep6 : BoundedNonunitPrimeSupport) (hBaseAux8 : LinearSystemSolutionHeightBound2)
    (hPreliminaryStep : RootProductCoefficientHeightBound)
    (hStepAux25 : BivariateFamilyHeightBound) (hConclusionStep : PolynomialGapFromIntegerGap) (hFinalTransfer :
        RootSetGapFromPolynomialGap)
    (hFirstTransfer : LogHeightLeSumCoordinateHeights2)
    (hThirdTransfer : ConjugatePointHeightReduction) (hIntermediateStep5 : PolynomialPairHeightReduction)
    (hFifthStep : OffCurveHeightReduction)
    (hFourthTransfer : TwentyPointInterpolationReduction) (hCombinationAux : RationalFunctionHeightLowerBoundReduction)
    (hSixthStep : BilinearExceptionalHeightReduction)
    (hSuccessorAux : NormalizedFieldRealizationReduction) (hSuccessorStep : FieldHeightToDistanceReduction)
    (hIterationAux2 : BilinearZerosOnLineOrCircle)
    (hSeventhStep2 : NormalizedComplexDistanceReduction) (hSevenConclusion : ComplexDistanceNormalization)
    (hG : Good G)
    (hT : HoldsForAllHigherIterates G 2 ArithmeticHeightEstimates2)
    (hL : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], NumberFieldBound g F →
      UniformFixedFieldGapBound F (growthIterate G 2) g) : HoldsForAllHigherIterates G 8 ComplexExceptionalDistanceBound := by
  have l₃ := lift_between_iterated_jumps hG (by norm_num : 3 < 4)
  have l₄ := lift_between_iterated_jumps hG (by norm_num : 4 < 5)
  have l₅ := lift_between_iterated_jumps hG (by norm_num : 5 < 6)
  have a₄ : BoundedFieldHeightEstimate (growthIterate G 4) := fun g F _ _ hF =>
    hFinalTransfer _ _ l₃ hPreliminaryStep F g
      (polynomial_gap_above_three hReductionAux8 hBase35 hConclusionStep hG hT hF.1 (hL g F hF) 3 le_rfl)
  have a₅ := hFifthStep _ _ l₄ a₄ (hThirdTransfer _ _ l₃ hBaseStep6)
    (hIntermediateStep5 _ _ l₃ hFirstTransfer hStepAux25)
  obtain ⟨-, -, hq, hd, -⟩ := hT 5 (by norm_num)
  have a₆ := hSixthStep _ _ l₅ hBase35 (hFourthTransfer _ _ l₄ hBaseAux8) a₅
    (hCombinationAux _ _ l₄ hStepAux25 (hT 4 (by norm_num)).1) hd hq
  have a₇ := hSeventhStep2 _ _ (lift_between_iterated_jumps hG (by norm_num : 6 < 7))
    (hSuccessorStep hInitial17) hIterationAux2
      (hSuccessorAux _ _ l₅ hInitial17) a₆
  exact HoldsForAllHigherIterates.exists_power_series_correction hG 7 fun _ l => hSevenConclusion _ _ l a₇

theorem distance_set_bounds_at_twelve (hPairInput5 : TwoAnchorDistanceReduction)
    (hPairTransfer : ComplexFourExceptionReduction)
    (hPairLift : ExceptionalDistancePlaneTransfer) (hNinthTransfer : CardinalityFromBoundedDistances)
    (hPairAux15 : PlaneCardinalityBoundReduction)
    (hPairConclusion2 : PlaneCardinalityCorollaryReduction) (hG : Good G)
    (hF : HoldsForAllHigherIterates G 4 fun G' => ComplexLineDistanceBound G' ∧ ComplexCircleDistanceBound G')
    (hC : HoldsForAllHigherIterates G 8 ComplexExceptionalDistanceBound) :
    FewOutliersOrBoundedDistances (growthIterate G 12) ∧ FewOutliersOrBoundedCardinality (growthIterate G 12) ∧
      BoundedDegreeVanishingPolynomial (growthIterate G 12) ∧ UniformPorosityBound (growthIterate G 12) := by
  have h₈ := hF 8 (by norm_num)
  have a₉ : HoldsForAllHigherIterates G 9 FewOutliersOrBoundedDistances :=
      HoldsForAllHigherIterates.exists_power_series_correction hG 8 fun _ l =>
    (hPairLift _).2
    (hPairTransfer _ _ l (hPairInput5 _ _ (lift_between_iterated_jumps hG (by norm_num : 7 < 8))) h₈.1
      h₈.2 (hC 8 le_rfl))
  have a₁₀ : HoldsForAllHigherIterates G 10 FewOutliersOrBoundedCardinality :=
    HoldsForAllHigherIterates.exists_power_series_correction hG 9 fun _ l => hNinthTransfer _ _ l (a₉ 9 le_rfl)
  have l := lift_between_iterated_jumps hG (by norm_num : 10 < 12)
  exact ⟨a₉ 12 (by norm_num), a₁₀ 12 (by norm_num), hPairAux15 _ _ l (a₁₀ 10 le_rfl),
    hPairConclusion2 _ _ l (a₁₀ 10 le_rfl)⟩

end ArithmeticResults.HomogeneousMap
