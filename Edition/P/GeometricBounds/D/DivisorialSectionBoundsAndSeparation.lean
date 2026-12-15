/- Reading edition
Defines divisorial bounds for logarithmic and regular sections and formulates how bounded
separation and dimension reduction yield a nonzero section of controlled size.
-/

import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

structure DifferentialField (n : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Fin n → K
  D : Basis (Fin n) K (Derivation ℚ K K)
  basis : IsTranscendenceBasis ℚ τ
  dual : IsDualToCoordinates D τ
  fg : (⊤ : IntermediateField ℚ K).FG

attribute [instance] DifferentialField.field DifferentialField.charZero

namespace DifferentialField
variable {n r : ℕ} (X : DifferentialField n)

def StructuralData (s : ℕ) (e : Fin r → X.K) : Prop := r ≤ s ∧ ∀ i, AlgOfSize2 s X.τ (e i)
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (placeVolumeSum X.D u) ^ m
def HasDivisorialBound (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop := ∀ O, IsDivisorial2 n O →
    ContainsRationalsAndCoordinates O t → ∃ u, X.Le O m f u
def HasUnitDivisorialBound (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop :=
  ∀ O, IsDivisorial2 n O → ContainsRationalsAndCoordinates O t → ∃ u, (∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def HasValuationGrowthBound (O : ValuationSubring X.K) (e : ℕ) (f : X.K) : Prop :=
  ∀ B, 1 ≤ B → (∀ l, O.valuation (X.τ l) ≤ B) → O.valuation f ≤ B ^ e
def HasApproximateUnitBound (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π, O.valuation π < 1 ∧ π ^ L * placeVolumeSum X.D u ≠ 0 ∧ X.HasValuationGrowthBound O (2 *
      n) (π ^ L * placeVolumeSum X.D u)⁻¹)
def HasBoundedValuationSeparation (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, IsBoundedDivisorial s X.τ O ∧ AlgOfSize2 s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end DifferentialField

structure Extension5 {n : ℕ} (B : DifferentialField n) : Type 1 where
  Y : DifferentialField n
  ι : B.K →+* Y.K
  map : ι ∘ B.τ = Y.τ
  r : ℕ
  t : Fin r → Y.K
  a : Y.K

structure SectionProblem (n : ℕ) : Type 1 where
  B : DifferentialField n
  N : ℕ
  y : Fin N → B.K
  m : ℕ
  log : Set (Extension5 B)
  reg : Set (Extension5 B)
  one : ∃ i, y i = 1
  basis : ∀ l, ∃ i, y i = B.τ l
  sub : reg ⊆ log
  nonempty : reg.Nonempty
  ne : ∀ C ∈ log, C.a ≠ 0
  cover : ∀ O : ValuationSubring B.K, (∀ q : ℚ, (q : B.K) ∈ O) → ∃ C ∈ log, ∃ O', ContainsRationalsAndCoordinates O' C.t ∧
      O'.comap C.ι = O

namespace SectionProblem
variable {n : ℕ} (P : SectionProblem n)

def Size2 (s : ℕ) : Prop := HasBoundedFieldGenerators s P.B.τ ∧ P.B.StructuralData s P.y ∧ P.m ≤ s ∧
  ∀ C ∈ P.log, HasBoundedFieldGenerators s C.Y.τ ∧ C.Y.StructuralData s C.t ∧ AlgOfSize2 s C.Y.τ C.a
def IsGlobalSection (L : ℕ) (f : P.B.K) : Prop := (∀ C ∈ P.log, C.Y.HasDivisorialBound C.t (P.m * L) (C.a ^ L * C.ι f)) ∧
  ∀ C ∈ P.reg, C.Y.HasUnitDivisorialBound C.t (P.m * L) (C.a ^ L * C.ι f)
def SatisfiesLogAndRegularBounds (L : ℕ) (f : P.B.K) : Prop := ∀ i, (∀ C ∈ P.log, C.Y.HasDivisorialBound C.t P.m (C.a *
    C.ι (P.y i * f))) ∧
  ∀ C ∈ P.reg, ∀ O, ContainsRationalsAndCoordinates O C.t → C.Y.HasApproximateUnitBound O L P.m (C.a * C.ι (P.y i * f))
end SectionProblem

def CoordinateFieldEmbeddingFacts : Prop := ∀ (n : ℕ) (Y : DifferentialField n), (∀ (X : DifferentialField n)
    (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ →
    (∀ j a, ι (X.D j a) = Y.D j (ι a)) ∧ (∀ u, ι (placeVolumeSum X.D u) = placeVolumeSum Y.D (ι ∘ u)) ∧
    (∀ s a, AlgOfSize2 s Y.τ (ι a) ↔ AlgOfSize2 s X.τ a) ∧ ∀ O, ∃ O' : ValuationSubring Y.K, O'.comap ι = O) ∧
  ∀ K : IntermediateField ℚ Y.K, (∀ l, Y.τ l ∈ K) → ∃ (X : DifferentialField n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K

def DivisorialVolumeFacts : Prop := ∀ (n : ℕ) (X : DifferentialField n) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin n) ℚ, Prime q → ContainsRationalsAndCoordinates O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      IsDivisorial2 n O ∧ ∀ u, aeval X.τ q * placeVolumeSum X.D u ∈ O) ∧
  (∀ l, IsCoordinatePole X.τ l O → IsDivisorial2 n O ∧ ∀ u, placeVolumeSum X.D u ∈ O) ∧
  ∀ π ≠ (0 : X.K), IsDivisorial2 n O → O.valuation π < 1 →
    ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * placeVolumeSum X.D u) u₀

def SectionFromPoweredReduction : Prop := ∀ (n e : ℕ) (P : SectionProblem n) (b Δ : P.B.K),
    P.SatisfiesLogAndRegularBounds (e + 2 * n * P.m + 1) b →
  (∀ C ∈ P.log, ∀ O, ContainsRationalsAndCoordinates O C.t → C.Y.HasValuationGrowthBound O e (C.ι Δ) ∧
      C.Y.HasValuationGrowthBound O e (C.a * C.ι (Δ * b))) →
    P.IsGlobalSection (e + 2 * n * P.m + 1) (b ^ (e + 2 * n * P.m + 1) * Δ)

variable (G : ℕ → ℕ)

def BoundedGeneratingCoordinates : Prop := ∀ (n : ℕ) (X : DifferentialField n), (∃ s, HasBoundedFieldGenerators s X.τ) ∧
    ∀ s, HasBoundedFieldGenerators s X.τ →
  ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧ y 1 = 1 ∧ gen y = ⊤ ∧
    y ∘ T = X.τ ∧ X.StructuralData (2 * s + 2) y

def IntegralAndValuationBounds : Prop := ∀ (s n : ℕ) (X : DifferentialField n), HasBoundedFieldGenerators s X.τ →
  (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded2 (G s) H ∧ ∀ O : ValuationSubring X.K, ContainsRationalsAndCoordinates O X.τ →
    O.valuation (aeval X.τ H) = 1 → ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O) ∧
  (∃ (N : ℕ) (e : Fin N → X.K), X.StructuralData (G s) e ∧
    ∀ x, IsIntegral (ring X.τ) x → (∀ l O, IsCoordinatePole X.τ l O → x / X.τ l ^ s ∈ O) → x ∈ rationalSpan e) ∧
  ∀ (N : ℕ) (w : Fin N → X.K) (O : ValuationSubring X.K), X.StructuralData s w →
    ((∀ i, X.τ i ∈ gen w) → ContainsRationalsAndCoordinates O w → ∀ φ ∉ O, ∃ O', IsBoundedDivisorial (G s) X.τ O' ∧
        ContainsRationalsAndCoordinates O' w ∧ φ ∉ O') ∧
    (IsBoundedDivisorial s X.τ O → (∃ l, w l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
      ∀ c : Fin N → ℚ, ∑ i, c i • w i ∈ O → ∑ i, c i * a i = 0)

def CommonDenominatorBound2 : Prop := ∀ s n : ℕ, n ≤ s → ∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded2 (G s) H ∧
  (∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → Bounded2 s c → ∃ c', Bounded2 (G s) c' ∧ H = c * c') ∧
    ∀ (X : DifferentialField n) (O : ValuationSubring X.K) (x : X.K), AlgOfSize2 s X.τ x →
        X.HasValuationGrowthBound O (G s) (aeval X.τ H * x)

def PointExpansionDescent : Prop :=
  ∀ (s n : ℕ) (X Y : DifferentialField n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ → HasBoundedFieldGenerators s Y.τ →
      HasBoundedFieldGenerators (G s) X.τ

def BoundedSectionSpan : Prop := ∀ (s n : ℕ) (P : SectionProblem n), P.Size2 s → ∃ (N : ℕ) (e : Fin N →
    P.B.K), P.B.StructuralData (G s) e ∧
  ∀ f, P.IsGlobalSection 1 f → f ∈ rationalSpan e

def BoundedDivisorialWitnesses : Prop := ∀ (s n m N r : ℕ) (X : DifferentialField n) (e : Fin N → X.K) (t : Fin r →
    X.K), HasBoundedFieldGenerators s X.τ → X.StructuralData s e →
  X.StructuralData s t → m ≤ s → ∀ f ∈ rationalSpan e, X.HasDivisorialBound t m f →
      ∀ O, ContainsRationalsAndCoordinates O t → ∃ u, X.StructuralData (G s) u ∧ X.Le O m f u

def DivisorialBoundSeparation : Prop := ∀ (s n m N r : ℕ) (X : DifferentialField n) (e : Fin N → X.K) (t : Fin r →
    X.K) (b : X.K), HasBoundedFieldGenerators s X.τ →
  X.StructuralData s e → X.StructuralData s t → m ≤ s → ¬ X.HasDivisorialBound t m b →
      X.HasBoundedValuationSeparation (G s) b {f | f ∈ rationalSpan e ∧ X.HasDivisorialBound t m f}

def UnitFrameImprovementOrSeparation : Prop := ∀ (s n m r : ℕ) (X : DifferentialField n) (t : Fin r →
    X.K) (b : X.K) (O : ValuationSubring X.K)
  (u : Fin n → X.K), HasBoundedFieldGenerators s X.τ → X.StructuralData s t → m ≤ s → AlgOfSize2 s X.τ b →
      ContainsRationalsAndCoordinates O t → X.StructuralData s u →
  (∀ i, O.valuation (u i) = 1) → placeVolumeSum X.D u ≠ 0 → X.Le O m b u ∨ (∃ u', X.StructuralData (G s) u' ∧
    (∀ i, O.valuation (u' i) = 1) ∧ O.valuation (placeVolumeSum X.D u) < O.valuation (placeVolumeSum X.D u')) ∨
      X.HasBoundedValuationSeparation (G s) b {f | X.HasUnitDivisorialBound t m f}

def ApproximateUnitBoundOrSeparation : Prop := ∀ (s n L m r : ℕ) (X : DifferentialField n) (t : Fin r →
    X.K) (b : X.K) (O : ValuationSubring X.K),
  HasBoundedFieldGenerators s X.τ → X.StructuralData s t → L ≤ s → m ≤ s → AlgOfSize2 s X.τ b → ContainsRationalsAndCoordinates O t →
    X.HasApproximateUnitBound O L m b ∨ X.HasBoundedValuationSeparation (G s) b {f | X.HasUnitDivisorialBound t m f}

def BasisShrinking : Prop := ∀ (s n L N : ℕ) (P : SectionProblem n) (e : Fin (N + 1) → P.B.K), P.Size2 s →
    P.B.StructuralData s e → L ≤ s →
  (∃ l, ¬ P.SatisfiesLogAndRegularBounds L (e l)) → ∃ e' : Fin N → P.B.K, P.B.StructuralData (G s) e' ∧ (∀ i, e' i ∈ rationalSpan e) ∧
    ∀ f ∈ rationalSpan e, (∀ i, P.IsGlobalSection 1 (P.y i * f)) → f ∈ rationalSpan e'

def BoundedNonzeroReduction : Prop := ∀ (s n L N : ℕ) (P : SectionProblem n) (e : Fin N → P.B.K), P.Size2 s →
    P.B.StructuralData s e → L ≤ s →
  ∀ f ∈ rationalSpan e, f ≠ 0 → (∀ i, P.IsGlobalSection 1 (P.y i * f)) → ∃ b ∈ rationalSpan e, b ≠ 0 ∧
      AlgOfSize2 (G s) P.B.τ b ∧ P.SatisfiesLogAndRegularBounds L b

def BoundedNonzeroSection : Prop := ∀ (s n : ℕ) (P : SectionProblem n) (f : P.B.K), P.Size2 s → f ≠ 0 →
    (∀ i, P.IsGlobalSection 1 (P.y i * f)) →
  ∃ (L : ℕ) (F : P.B.K), 0 < L ∧ L ≤ G s ∧ F ≠ 0 ∧ AlgOfSize2 (G s) P.B.τ F ∧ P.IsGlobalSection L F

def EmbeddingFactsFromDualDerivations : Prop := LogJacobianBounds.DualDerivationsExist2 →
    LogJacobianBounds.DerivationBasisExtensionality → CoordinateFieldEmbeddingFacts
def VolumeFactsFromRationalEstimates : Prop := BoundedGeneratingCoordinates → LogJacBoundsAtCoordPlaces →
    DivisorialLogJacobianUnitBound → DivisorialVolumeFacts
def PoweredReductionFromVolumeFacts : Prop := DivisorialVolumeFacts → SectionFromPoweredReduction
def IntegralBoundsFromWeightEstimates : Prop := BoundedGeneratingCoordinates → ∀ G G', Lift G G' →
    BoundedGoodDiscriminantExists G → BoundedIntegralSpanExists G → BoundedDivisorialValuationLift G → CutOutInWeight2 G →
  IntegralAndValuationBounds G'
def LiftConsequence : Prop := ∀ G G', Lift G G' → CommonDenominatorBound2 G'
def ExpansionDescentFromMonicGenerator : Prop := CoordinateFieldEmbeddingFacts → ∀ G G', Lift G G' →
    Size2.BoxEstimates G → BoundedGeneratorExistence G → PointExpansionDescent G'
def SectionSpanFromPoleBounds : Prop := LogJacobianBounds.PoleValuationExistence → CoordinateFieldEmbeddingFacts →
    DivisorialVolumeFacts → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  IntegralAndValuationBounds G → CommonDenominatorBound2 G → BoundedSectionSpan G'
def SeparationFromBoundedWitnesses : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G →
    IntegralAndValuationBounds G → BoundedDivisorialWitnesses G → DivisorialBoundSeparation G'
def FrameImprovementFromTensorBounds : Prop := DerivationDetCriterion → ResidueIndepSubsetOfDerivStable →
    ∀ G G', Lift G G' → Size2.BoxEstimates G → ScalarExtensionEquiv G → BoundedTensorSublattice G →
    UnitFrameImprovementOrSeparation G'
def UnitAlternativeFromImprovement : Prop := ∀ G G', IteratedLift 1 G G' → UnitFrameImprovementOrSeparation G →
    ApproximateUnitBoundOrSeparation G'
def BasisShrinkingReduction : Prop := CoordinateFieldEmbeddingFacts → ∀ G G', Lift G G' → Size2.BoxEstimates G →
    IntegralAndValuationBounds G → DivisorialBoundSeparation G → ApproximateUnitBoundOrSeparation G →
  BasisShrinking G'
def NonzeroReductionFromDimensionDrop : Prop := ∀ G G', IteratedLift 1 G G' → BasisShrinking G → BoundedNonzeroReduction G'
def NonzeroSectionFromReduction : Prop := CoordinateFieldEmbeddingFacts → SectionFromPoweredReduction →
    ∀ G G', Lift G G' → Size2.BoxEstimates G → CommonDenominatorBound2 G → BoundedSectionSpan G →
  BoundedNonzeroReduction G → BoundedNonzeroSection G'

end ArithmeticCore.MilnorWood2.Cone
