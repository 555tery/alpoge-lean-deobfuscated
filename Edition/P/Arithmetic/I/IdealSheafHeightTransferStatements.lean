/- Reading edition
Defines the valuation, ideal generation, logarithmic Jacobian, and inequality transfer
statements needed to pass from bounded pairs to ideal sheaf height bounds.
-/

module
public import P.Arithmetic.I.IdealSheafWeilAndHeightInequalities
public import P.Arithmetic.P.ProjectiveModelDivisorStatements
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open StatementData AlgebraicGeometry NumberField Module IsLocalRing ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.SchemeSetting2 Variety2

def DivisorialPoleValuationExists : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (R : Subalgebra ℚ M) (D : ι → Derivation ℚ M M) (H ρ : M), IsTranscendenceBasis ℚ τ →
  (⊤ : IntermediateField ℚ K).FG → Algebra.IsAlgebraic K M → (∀ x : M, IsAlgebraic R x) → R.FG →
  (∀ j, ∀ r ∈ R, IsIntegral R (D j r)) → H ∈ R → H ≠ 0 → (∀ j, IsIntegral R (D j H / H)) → IsIntegral R (H * ρ) →
  ¬ IsIntegral R ρ → ∃ O : ValuationSubring M, IsDivisorial2 ℚ n (O.comap (algebraMap K M)) ∧ (∀ r ∈ R, r ∈ O) ∧ ρ ∉ O ∧
    ∀ j (x : K), D j (algebraMap K M x) / algebraMap K M x ∈ O

def DivisorialComapOfAlgebraic : Prop := ∀ (K M : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] (n : ℕ)
  (O : ValuationSubring M), Algebra.IsAlgebraic K M → IsDivisorial2 ℚ n O → IsDivisorial2 ℚ n (O.comap (algebraMap K M))

def DivisorialOverNumberField : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (O : ValuationSubring K), IsDivisorial2 ℚ n O → IsDivisorial2 k n O

def IdealLogJacobianValuationBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (U : V.X.affineOpens) (s n : ℕ)
  (t : Fin s → V.K) (τ : Fin V.dim → V.K) (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.Divisor2)
  (φ κ : V.K) (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin n → V.K), (∃ x, x ∈ U.1) → AffineCoordinates U t →
  (∀ a b, shiftDerivation b (τ a) = if a = b then 1 else 0) → K.IsDivisorOf2 (φ • wedge2 τ) → K.IsEquationOn2 U κ →
  IsLogCanonicalWithIdeal Y c W → GeneratesIdealOn Y U h → GeneratesIdealOn W U j → (∃ i, h i ≠ 0) ∧ (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 →
    ∀ O : ValuationSubring V.K, IsDivisorial2 ℚ V.dim O → ContainsCoords O t → ∃ (u : Fin V.dim → V.K) (i : Fin n),
      1 ≤ O.valuation ((κ / (φ * j l)) ^ c.den * h i ^ c.num * (Matrix.of fun a b => shiftDerivation b (u a) / u a).det ^ c.den)

def IdealSupportAndGenerators : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (Y : V.X.IdealSheafData),
  (Y ≠ ⊥ → Y.support ≠ ⊤) ∧ ∀ U : V.X.affineOpens, ∃ (n : ℕ) (h : ℕ → V.K), (∀ i ≥ n, h i = 0) ∧
    ∀ m ≥ n, GeneratesIdealOn Y U fun i : Fin m => h i

def LocalWeilEquationBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (Y : V.X.IdealSheafData)
  (l : V.LocalHeight2) (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), IsWeilFunction2 Y l →
  GeneratesIdealOn Y U h → AffineCoordinates U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
    (P : V.RationalPoint2 F) (w : IndexSet F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (⨆ i, w.norm (P.value2 (h i)))| ≤ Real.log (w.bound N')

def WeilFunctionsExist : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (Y : V.X.IdealSheafData),
  ∃ l, IsWeilFunction2 Y l

def UnitWeightLogCanonicalCriterion : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (Y : V.X.IdealSheafData),
  IsStrictNormalCrossingsDivisor Y → IsLogCanonical Y 1

def CotangentLogCanonicalCriterion : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (Y : V.X.IdealSheafData)
  (r : ℕ), (∀ x ∈ Y.support, IsClosed ({x} : Set V.X) → ∃ z : Fin (r + 1) → V.X.presheaf.stalk x,
    IsCotangentIndependent z ∧ ∀ i, algebraMap _ V.K (z i) ∈ idealGerms Y x) → IsLogCanonical Y (r + 1 : ℕ)

variable (G : ℕ → ℕ)

def BoundedValuationJacobianWitness : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), PairBounded2 g P T → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → e ≤ g → (∀ j, AlgOfSize2 g (P.x ∘ T) (t j)) →
  (∀ i, AlgOfSize2 g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) → (∀ O : ValuationSubring P.K, IsDivisorial2 ℚ P.n O →
    ContainsCoords O t → ∃ u i, 1 ≤ O.valuation (b i * P.logJacobian2 u ^ e)) →
  ∀ O : ValuationSubring P.K, ContainsCoords O t → ∃ u i, (∀ l, AlgOfSize2 (G g) (P.x ∘ T) (u l)) ∧ P.logJacobian2 u ≠ 0 ∧
    1 ≤ O.valuation (b i * P.logJacobian2 u ^ e)

def BoundedPlaceJacobianWitness : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), PairBounded2 g P T → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → s ≤ g → n ≤ g → e ≤ g →
  (∀ j, AlgOfSize2 g (P.x ∘ T) (t j)) → (∀ i, AlgOfSize2 g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) →
  (∀ O : ValuationSubring P.K, IsDivisorial2 ℚ P.n O → ContainsCoords O t →
    ∃ u i, 1 ≤ O.valuation (b i * P.logJacobian2 u ^ e)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : IndexSet F), ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z →
    (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorialPNat g)) → ∃ u i, (∀ l, AlgOfSize2 (G g) (P.x ∘ T) (u l)) ∧
      P.logJacobian2 u ≠ 0 ∧
        1 ≤ w.bound (factorialPNat (G g)) * (w.norm (z.val (b i)) * w.norm (z.val (P.logJacobian2 u)) ^ e)

def DivisorialValuationReduction : Prop := LogJacobianBounds.PoleValuationExistence → EffectiveDerivationBounds.ValuationDerivationBound → DivisorialComapOfAlgebraic → DivisorialPoleValuationExists
def DeriveIdealJacobianValuationBound : Prop := AffineValuationCenter → KaehlerRankEqDim → DetPairingExists → DivisorialOverNumberField → IdealLogJacobianValuationBound
def LocalWeilBoundReduction : Prop := ProductFormulaProperties → AdjoinBoundedValues → AffinePartitionOfUnity → LocalWeilEquationBound
def DeriveValuationJacobianWitness : Prop := LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality → DivisorialPoleValuationExists → ∀ G G', Lift G G' →
  Size2.BoxEstimates G → BoundedAlgebraicElementCount G → AlgebraicDerivativeGrowthBound G → EffectiveDerivationBounds.TranscendenceBasisModel G → BoundedValuationJacobianWitness G'
def TransferJacobianWitnessToPlaces : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → ValuationToNormLowerBound G →
  BoundedValuationJacobianWitness G → BoundedPlaceJacobianWitness G'
def AtlasInequalityTransfer : Prop := ProductFormulaProperties → DualBasisAndAlgebraicRelations → KaehlerRankEqDim → DetPairingExists → AffineCanonicalFormIntegral → IdealLogJacobianValuationBound →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → CoordinateExistence G → AtlasCoordinateBound G → BoundedPlaceJacobianWitness G → PlaceTruncatedLogJacobianBound G →
    ParameterHeightFromSections G → (SharpPairInequality G → SharpIdealAtlasInequality G') ∧ (UniformPairInequality G → UniformIdealAtlasInequality G')
def IdealAtlasToHeightTransfer : Prop := ProductFormulaProperties → FiniteAtlasExistence → BigDivisorIsBigBy → DualBasisAndAlgebraicRelations → KaehlerRankEqDim → DetPairingExists →
  AdjoinBoundedValues → Complete2.LocalWeilEquationBound → GenericProperClosedFacts → IdealSupportAndGenerators → LocalWeilEquationBound → ∀ G₀, AtlasCoordinateBound G₀ →
    ∀ G, (SharpIdealAtlasInequality G → SharpIdealPairInequality) ∧ (UniformIdealAtlasInequality G → UniformIdealPairInequality)
def RemoveAuxiliaryIdeal : Prop := ProductFormulaProperties → AffineCoordinatesExist → SharpIdealPairInequality → SharpIdealInequality
def finiteWeilFromAtlas : Prop := ProductFormulaProperties → FiniteAtlasExistence → AdjoinBoundedValues → IdealSupportAndGenerators → WeilFunctionsExist
def DeriveUnitWeightCriterion : Prop := NormalCrossingDivisorExists → CanonicalDivisorExistence → AffineCoordinatesExist → KaehlerRankEqDim →
  AffineNormalCrossingFrame → UnitWeightLogCanonicalCriterion
def DeriveCotangentCriterion : Prop := ClosedCenterDominating → ClosedPointParametersExist → AffineCoordinatesExist → LocalCoordDifferentialBasis →
  WedgeSumCollapse → SelectUnitJacobianSubframe → KaehlerRankEqDim → IdealSupportAndGenerators → CotangentLogCanonicalCriterion

end ArithmeticCore.Complete2.IdealSheafHeightBounds
