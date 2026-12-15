/- Reading edition
Defines implications connecting octic parametrization, arithmetic bounds, genus
obstructions and the classification of low genus curves on Fermat surfaces.
-/

import P.Arithmetic.P.PlaneOcticAndFermatSurfaceStatements

noncomputable section
namespace ArithmeticCore.PlaneOctic2
open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

def PrimitiveSumRadicalBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), NondegenerateZeroSum s →
  (OctavicParametrization fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * smallOrderCount s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def FourNonzeroTermsHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (NondegenerateZeroSum fun i => c i * x i ^ N) → sourceHeightLe 28 N c x

def ActiveKeysBounded : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  genus2 k L ≤ 1 → HasSimpleOrCubicModel k L

def CurveSpaceFiniteDimensional : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  FiniteDimensional k (regularDifferentials2 k L)

def EighthPowerWitnessImpliesOctic : Prop := ∀ (K : Type) [Field K] (u : Fin 4 → K), OctavicParametrization u → OnPermutedOctic u

def OcticImpliesEighthPowerWitness : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K), ∑ i, u i = 0 →
  OnPermutedOctic u → OctavicParametrization u

def OcticConverseFromParametrization : Prop := IsRightInvertible → OcticImpliesEighthPowerWitness

def FiniteOcticPointsOutsideEllipticImage : Prop := ∀ (F : Type) [Field F] [CharZero F],
  {u : Fin 4 → F | u 3 = -32 ∧ ∑ i, u i = 0 ∧ planeOcticForm u = 0 ∧ u ∉ ellipticToOctic '' hScale11 F}.Finite

def FiniteExceptionsOfRightInverseBirational : Prop := IsRightInvertible → Birational2 → FiniteOcticPointsOutsideEllipticImage

def FullTupleBoundFromRadicalBound : Prop := PrimitiveSumRadicalBound → EighthPowerWitnessImpliesOctic → FullTupleHeightBound

def InfinitudeFromBoundAndDescent : Prop := FullTupleHeightBound → FiniteOcticPointsOutsideEllipticImage → FullTupleInfinitudeEquivalence

def EighthPowerFinitenessFromDescent : Prop := FullTupleHeightBound → FiniteOcticPointsOutsideEllipticImage → EighthPowerSumFiniteness

def OffLinesFromFourNonzeroTerms : Prop := FourNonzeroTermsHeightBound → sourceOffLines

def CurveFunctionFieldLift : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : Polynomial k), Squarefree f →
  0 < f.natDegree → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (t y : L), IsCurveFunctionField k L ∧ QuadraticPolynomialModel f t y

def OcticGeometryFromParametrization : Prop := IsRightInvertible → CurveFunctionFieldLift → OcticIrreducibleAndPermutesDistinct

def LowGenusPowerOcticOver (k : Type) [Field k] : Prop := ∀ (L : Type) [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  IsCurveFunctionField k L → genus2 k L ≤ 1 → HasTranscendentalRatio k a → (NondegenerateZeroSum fun i => a i ^ N) → OnPermutedOctic fun i => a i ^ N

def ComplexOcticFromQuadrilateralBound : Prop := QuadrilateralBound.LowGenusQuadrilateralConclusion → EighthPowerWitnessImpliesOctic → LowGenusPowerOcticOver ℂ

def LowGenusPowerOctic : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], LowGenusPowerOcticOver k

def LowGenusOcticFromComplexCase : Prop := ActiveKeysBounded → QuadraticModelGenusFormula → CurveFunctionFieldLift → LowGenusPowerOcticOver ℂ → LowGenusPowerOctic

def EllipticPowerGenusObstruction : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (P : L × L) (τ : L) (c : k)
  (m n : ℕ), IsCurveFunctionField k L → P ∈ hScale11 L → Transcendental k P.1 → c ≠ 0 → 0 < m → 2 * m < n →
    τ ^ n = c • (P.1 + 1) ^ m → 2 ≤ genus2 k L

def GenusObstructionFromFiniteDimension : Prop := CurveSpaceFiniteDimensional → EllipticPowerGenusObstruction

def OcticExponentAndRatioRigidity : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  IsCurveFunctionField k L → genus2 k L ≤ 1 → HasTranscendentalRatio k a → ∑ i, a i ^ N = 0 → (OnPermutedOctic fun i => a i ^ N) →
    N = 8 ∧ ∀ i j, i ≠ j → Transcendental k (a i / a j)

def OcticRigidityFromGenusObstruction : Prop := IsRightInvertible → Birational2 → EllipticPowerGenusObstruction → OcticExponentAndRatioRigidity

def OcticQuadricsAfterPermutation : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L),
  (OctavicParametrization fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8)) →
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ SatisfiesOcticQuadrics δ β γ (a ∘ swapOneSucc j)

def LineConeEquality : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (ζ η : k) (a : Fin 4 → L),
  HasTranscendentalRatio k a → HasPairedRatios ζ η a → homogeneousVanishingLocus k a = {x | HasPairedRatios ζ η x}

def QuadricConeEquality : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (δ β γ : k)
  (a : Fin 4 → L), δ ^ 2 = -2 → β ^ 8 = 4 → γ ^ 8 = 4 → HasTranscendentalRatio k a → SatisfiesOcticQuadrics δ β γ a →
    homogeneousVanishingLocus k a = {x | SatisfiesOcticQuadrics δ β γ x}

def GenusOneQuadricRealization : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (δ β γ : k), δ ^ 2 = -2 → β ^ 8 = 4 →
  γ ^ 8 = 4 → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), IsCurveFunctionField k L ∧ genus2 k L = 1 ∧
    HasTranscendentalRatio k a ∧ SatisfiesOcticQuadrics δ β γ a ∧ ∑ i, a i ^ 8 = 0

def QuadricRealizationFromCurveModels : Prop := QuadraticModelGenusFormula → CurveFunctionFieldLift → GenusOneQuadricRealization

def FermatClassificationReduction : Prop := LowGenusPowerOctic → OcticExponentAndRatioRigidity → OcticImpliesEighthPowerWitness → OcticQuadricsAfterPermutation → LineConeEquality → QuadricConeEquality → GenusOneQuadricRealization → LowGenusFermatClassification

end ArithmeticCore.PlaneOctic2
