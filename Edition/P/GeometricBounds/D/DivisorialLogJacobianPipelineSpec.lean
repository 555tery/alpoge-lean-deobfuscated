/- Reading edition
Defines function-field transcendence frames, bounded divisorial valuations, logarithmic
Jacobian valuation bounds, separation predicates, and the modular implication
specifications for constructing bounded auxiliary forms.
-/

import P.GeometricBounds.U.UniformExplicitBoundStatements
import P.GeometricBounds.E.EffectiveValuationAndDerivationInputs

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

structure DifferentialFieldPresentation (d : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  y : Fin (d + 2) → K
  T : Fin n → Fin (d + 2)
  D : Basis (Fin n) K (Derivation ℚ K K)
  injective : Function.Injective y
  zero : y 0 = 0
  one : y 1 = 1
  top : gen y = ⊤
  basis : IsTranscendenceBasis ℚ (y ∘ T)
  dual : IsDualToCoordinates D (y ∘ T)

attribute [instance] DifferentialFieldPresentation.field DifferentialFieldPresentation.charZero

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def IsBoundedDivisorial (s : ℕ) (τ : Fin n → K) (O : ValuationSubring K) : Prop := ∃ z : Fin (n - 1) →
    K, ContainsRationalsAndCoordinates O z ∧
  (∀ i, AlgOfSize2 s τ (z i)) ∧ ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def IsCoordinatePole (τ : Fin n → K) (l : Fin n) (O : ValuationSubring K) : Prop :=
    IsCoordinateValuation O (Function.update τ l (τ l)⁻¹) l

abbrev rationalSpan {N : ℕ} (e : Fin N → K) : Submodule ℚ K := Submodule.span ℚ (Set.range e)
end

namespace DifferentialFieldPresentation
variable {d : ℕ} (X : DifferentialFieldPresentation d)

abbrev τ : Fin X.n → X.K := X.y ∘ X.T
def StructuralData (s : ℕ) {N : ℕ} (e : Fin N → X.K) : Prop := N ≤ s ∧ ∀ i, AlgOfSize2 s X.τ (e i)
def Good (O : ValuationSubring X.K) : Prop := ContainsRationalsAndCoordinates O X.y ∧ ∀ a b, a ≠ b → O.valuation (X.y a - X.y b) = 1
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin X.n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (placeVolumeSum X.D u) ^ m
def HasDivisorialBound (m : ℕ) (f : X.K) : Prop := ∀ O, IsDivisorial2 X.n O → ∃ u, X.Le O m f u
def IsForm2 (m : ℕ) (f : X.K) : Prop :=
  ∀ O, IsDivisorial2 X.n O → ∃ u, (X.Good O → ∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def HasApproximateUnitBound (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ 1 ≤ O.valuation (π ^ L * placeVolumeSum X.D u))
def SatisfiesLogAndRegularBounds (L m j : ℕ) (f : X.K) : Prop := (∀ a, X.HasDivisorialBound m (X.y a ^ j * f)) ∧
    ∀ O, X.Good O → X.HasApproximateUnitBound O L m f
def HasBoundedValuationSeparation (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, IsBoundedDivisorial s X.τ O ∧ AlgOfSize2 s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end DifferentialFieldPresentation

def LogJacBoundsAtCoordPlaces : Prop := ∀ (d : ℕ) (X : DifferentialFieldPresentation d) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin X.n) ℚ, Prime q → ContainsRationalsAndCoordinates O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      IsDivisorial2 X.n O ∧ ∀ u, aeval X.τ q * placeVolumeSum X.D u ∈ O) ∧
  ∀ l, IsCoordinatePole X.τ l O → IsDivisorial2 X.n O ∧ ∀ u, placeVolumeSum X.D u ∈ O

def ResidueIndepSubsetOfDerivStable : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (u : Fin n → K)
  (D : Fin n → Derivation ℚ K K), AlgebraicIndependent ℚ u → IsDualToCoordinates D u →
      ContainsRationalsAndCoordinates O u → (∀ j, ∀ x ∈ O, D j x ∈ O) →
    ∃ I : Fin (n - 1) → Fin n, ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval (u ∘ I) P) = 1

def DivisorialLogJacobianUnitBound : Prop := ∀ (d : ℕ) (X : DifferentialFieldPresentation d) (O :
    ValuationSubring X.K) (π : X.K), IsDivisorial2 X.n O → π ≠ 0 →
  O.valuation π < 1 → ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * placeVolumeSum X.D u) u₀

def FormOfWeightedPowerProduct : Prop := ∀ (d L m j : ℕ) (X : DifferentialFieldPresentation d) (b : X.K) (Δ :
    MvPolynomial (Fin (d + 2)) ℤ), X.SatisfiesLogAndRegularBounds L m (j + 1) b →
  Δ.totalDegree ≤ L → aeval X.y Δ * b ∈ Algebra.adjoin ℚ (Set.range X.y) →
    ∀ a, X.IsForm2 (m * L) (X.y a ^ (j * L) * (b ^ L * aeval X.y Δ))

variable (G : ℕ → ℕ)

def BoundedGoodDiscriminantExists : Prop := ∀ (g d : ℕ) (X : DifferentialFieldPresentation d), X.StructuralData g X.y →
    ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  Bounded2 (G g) H ∧ ∀ O : ValuationSubring X.K, ContainsRationalsAndCoordinates O X.τ → O.valuation (aeval X.τ H) = 1 →
    X.Good O ∧ ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O

def BoundedIntegralDenominator : Prop := ∀ (g d : ℕ) (X : DifferentialFieldPresentation d), X.StructuralData g X.y →
    ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  Bounded2 (G g) H ∧ ∀ m f, X.IsForm2 m f → IsIntegral (ring X.τ) (aeval X.τ H ^ m * f)

def BoundedIntegralSpanExists : Prop := ∀ (g d : ℕ) (X : DifferentialFieldPresentation d), X.StructuralData g X.y →
    ∃ (N : ℕ) (e : Fin N → X.K), X.StructuralData (G g) e ∧
  ∀ x, IsIntegral (ring X.τ) x → (∀ l O, IsCoordinatePole X.τ l O → x / X.τ l ^ g ∈ O) → x ∈ rationalSpan e

def BoundedFormSpaceSpanExists : Prop := ∀ (g d m : ℕ) (X : DifferentialFieldPresentation d), X.StructuralData g X.y →
    m ≤ g → ∃ (N : ℕ) (e : Fin N → X.K),
  X.StructuralData (G g) e ∧ ∀ f, X.IsForm2 m f → f ∈ rationalSpan e

def BoundedWitnessForDivisorialBound : Prop := ∀ (s d m N : ℕ) (X : DifferentialFieldPresentation d) (e : Fin N →
    X.K), X.StructuralData s X.y → X.StructuralData s e → m ≤ s →
  ∀ f ∈ rationalSpan e, X.HasDivisorialBound m f → ∀ O : ValuationSubring X.K, (∀ q : ℚ, (q : X.K) ∈ O) →
      ∃ u, X.StructuralData (G s) u ∧ X.Le O m f u

def BoundedDivisorialValuationLift : Prop := ∀ (s d N : ℕ) (X : DifferentialFieldPresentation d) (w : Fin N →
    X.K) (φ : X.K) (O : ValuationSubring X.K),
  X.StructuralData s X.y → X.StructuralData s w → (∀ i, X.τ i ∈ gen w) → ContainsRationalsAndCoordinates O w →
      φ ∉ O → ∃ O', IsBoundedDivisorial (G s) X.τ O' ∧ ContainsRationalsAndCoordinates O' w ∧ φ ∉ O'

def CutOutInWeight2 : Prop := ∀ (s d N : ℕ) (X : DifferentialFieldPresentation d) (φ : Fin N →
    X.K) (O : ValuationSubring X.K), X.StructuralData s X.y → X.StructuralData s φ →
  IsBoundedDivisorial s X.τ O → (∃ l, φ l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
    ∀ c : Fin N → ℚ, ∑ i, c i • φ i ∈ O → ∑ i, c i * a i = 0

def SeparateNonDivisorialElement : Prop := ∀ (s d m N : ℕ) (X : DifferentialFieldPresentation d) (e : Fin N →
    X.K) (b : X.K), X.StructuralData s X.y → X.StructuralData s e → m ≤ s →
  ¬ X.HasDivisorialBound m b → X.HasBoundedValuationSeparation (G s) b {f | f ∈ rationalSpan e ∧ X.HasDivisorialBound m f}

def LogJacobianImprovementOrSeparation : Prop := ∀ (s d m : ℕ) (X : DifferentialFieldPresentation d) (b :
    X.K) (O : ValuationSubring X.K) (u : Fin X.n → X.K), X.StructuralData s X.y →
  m ≤ s → AlgOfSize2 s X.τ b → X.Good O → X.StructuralData s u → (∀ i, O.valuation (u i) = 1) → placeVolumeSum X.D u ≠ 0 →
  X.Le O m b u ∨ (∃ u', X.StructuralData (G s) u' ∧ (∀ i, O.valuation (u' i) = 1) ∧
    O.valuation (placeVolumeSum X.D u) < O.valuation (placeVolumeSum X.D u')) ∨
        X.HasBoundedValuationSeparation (G s) b {f | X.IsForm2 m f}

def ApproxUnitBoundOrSeparation : Prop := ∀ (s d L m : ℕ) (X : DifferentialFieldPresentation d) (b : X.K) (O :
    ValuationSubring X.K), X.StructuralData s X.y → 0 < L →
  L ≤ s → m ≤ s → AlgOfSize2 s X.τ b → X.Good O → X.HasApproximateUnitBound O L m b ∨
      X.HasBoundedValuationSeparation (G s) b {f | X.IsForm2 m f}

def BoundedSpanReduction : Prop := ∀ (s d L m j N : ℕ) (X : DifferentialFieldPresentation d) (e : Fin (N + 1) →
    X.K), X.StructuralData s X.y → X.StructuralData s e → 0 < L →
  L + m + j ≤ s → (∃ l, ¬ X.SatisfiesLogAndRegularBounds L m j (e l)) → ∃ e' : Fin N → X.K, X.StructuralData (G s) e' ∧
      (∀ i, e' i ∈ rationalSpan e) ∧
    ∀ f ∈ rationalSpan e, (∀ a, X.IsForm2 m (X.y a ^ j * f)) → f ∈ rationalSpan e'

def BoundedNonzeroWitnessInSpan : Prop := ∀ (s d L m j N : ℕ) (X : DifferentialFieldPresentation d) (e : Fin N →
    X.K), X.StructuralData s X.y → X.StructuralData s e → 0 < L →
  L + m + j ≤ s → ∀ f ∈ rationalSpan e, f ≠ 0 → (∀ a, X.IsForm2 m (X.y a ^ j * f)) →
    ∃ b ∈ rationalSpan e, b ≠ 0 ∧ AlgOfSize2 (G s) X.τ b ∧ X.SatisfiesLogAndRegularBounds L m j b

def BoundedAuxiliaryFormExists : Prop := ∀ (g d : ℕ) (X : DifferentialFieldPresentation d), X.StructuralData g X.y →
    ∃ (m j : ℕ) (f : X.K), 0 < m ∧ m + j ≤ G g ∧
  g * m ≤ (g + 1) * j ∧ f ≠ 0 ∧ AlgOfSize2 (G g) X.τ f ∧ ∀ a, X.IsForm2 m (X.y a ^ j * f)

def DeriveLogJacBoundsAtCoordPlaces : Prop := CoordinateValuationProps → DivisorialDerivationGrowth →
    DerivationDetCriterion → LogJacBoundsAtCoordPlaces
def DeriveResidueIndepSubset : Prop := DerivativeUnitDrop → ResidueIndepSubsetOfDerivStable
def DeriveUniformizerLogJacBound : Prop := DivisorialDerivationGrowth → LogJacobianBounds.DualDerivationsExist2 →
    LogJacobianBounds.DerivationBasisExtensionality → DivisorialLogJacobianUnitBound
def DerivePowerLiftToUnitBound : Prop := DivisorialLogJacobianUnitBound → FormOfWeightedPowerProduct
def DeriveGoodDiscriminantExists : Prop := DerivativeClearsIntegralElements → ∀ G G', Lift G G' →
    Size2.BoxEstimates G → BoundedGeneratorExistence G → BoundedGoodDiscriminantExists G'
def BoundedIntegralDenominatorReduction : Prop := LogJacobianBounds.PoleValuationExistence → LogJacBoundsAtCoordPlaces →
    ∀ G, BoundedGoodDiscriminantExists G → BoundedIntegralDenominator G
def DeriveIntegralSpanExists : Prop := LogJacobianBounds.PoleValuationExistence → ∀ G G', Lift G G' →
    Size2.BoxEstimates G → BoundedGeneratorExistence G → BoundedIntegralSpanExists G'
def DeriveFormSpaceSpanExists : Prop := LogJacBoundsAtCoordPlaces → ∀ G G', Lift G G' → Size2.BoxEstimates G →
    BoundedIntegralDenominator G → BoundedIntegralSpanExists G → BoundedFormSpaceSpanExists G'
def DeriveBoundedDivisorialLift : Prop := LogJacobianBounds.PoleValuationExistence → ∀ G, Size2.IntegralNormalization2 G →
    BoundedDivisorialValuationLift G
def DeriveLinearRelationCutout : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → CutOutInWeight2 G'
def DeriveNonDivisorialSeparation : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G →
    BoundedWitnessForDivisorialBound G → BoundedDivisorialValuationLift G → SeparateNonDivisorialElement G'
def UnitHeightStep : Prop := DerivationDetCriterion → ResidueIndepSubsetOfDerivStable → ∀ G G', Lift G G' →
    Size2.BoxEstimates G → ScalarExtensionEquiv G → BoundedTensorSublattice G → LogJacobianImprovementOrSeparation G'
def DeriveApproxUnitBoundOrSep : Prop := ∀ G G', IteratedLift 1 G G' → LogJacobianImprovementOrSeparation G →
    ApproxUnitBoundOrSeparation G'
def BoundedSpanReductionOfLift : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → CutOutInWeight2 G →
    SeparateNonDivisorialElement G → ApproxUnitBoundOrSeparation G → BoundedSpanReduction G'
def DeriveBoundedApproxDescent : Prop := ∀ G G', IteratedLift 1 G G' → BoundedSpanReduction G → BoundedNonzeroWitnessInSpan G'
def DeriveAuxiliaryFormExists : Prop := LogWronskianValuationBound → FormOfWeightedPowerProduct → ∀ G G',
    Lift G G' → Size2.BoxEstimates G → BoundedFormSpaceSpanExists G → BoundedNonzeroWitnessInSpan G →
    BoundedAuxiliaryFormExists G'

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
