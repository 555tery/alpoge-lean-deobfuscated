/- Reading edition
Defines valuative boundedness of functions and many reduction propositions about
transcendence denominators, traces, dimension counts, big divisors, bounded values on
adjoined algebras, partitions of unity and local Weil function estimates.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 Variety2

def IsValuativelyBounded (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] (b : ι → K) (e : ℕ) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∀ B, 1 ≤ B → (∀ i, O.valuation (b i) ≤ B) →
    O.valuation f ≤ B ^ e

def TranscendenceDenominatorExists : Prop := ∀ (k K ι : Type) [Field k] [Field K] [Algebra k K] [Finite ι] (n : ℕ) (τ : Fin n → K)
  (b : ι → K), IsTranscendenceBasis k τ → ∃ (q : MvPolynomial (Fin n) k) (c : ℕ), q ≠ 0 ∧
    ∀ i, IsValuativelyBounded k τ c (MvPolynomial.aeval τ q * b i)

def TraceIsBoundedPolynomial : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n e : ℕ) (τ : Fin n → K) (f : K),
  AlgebraicIndependent k τ → IsValuativelyBounded k τ e f → ∃ Q : MvPolynomial (Fin n) k, (∀ i, Q.degreeOf i ≤ e) ∧
    (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) = MvPolynomial.aeval τ Q

def BoundedFunctionsDimBound : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (b : ι → K), IsTranscendenceBasis k τ → (⊤ : IntermediateField k K).FG → ∃ C : ℕ,
    ∀ (e N : ℕ) (f : Fin N → K), LinearIndependent k f → (∀ j, IsValuativelyBounded k b e (f j)) → N ≤ C * (e + 1) ^ n

def FiniteAtlasExistence : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (ι : Type) [Finite ι]
  (D : ι → V.Divisor2), ∃ (q s : ℕ) (𝒜 : V.Atlas2 q s), (∀ i, ∃ x, x ∈ (𝒜.U i).1) ∧
    ∀ a i, ∃ f, (D a).IsEquationOn2 (𝒜.U i) f

def BigDivisorIsBigBy : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (A : V.Divisor2), A.IsBig2 →
  ∃ m σ, A.IsBigBy2 m σ

def AdjoinBoundedValues : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (ι : Type) (t : ι → V.K) (f : V.K),
  f ∈ Algebra.adjoin k (Set.range t) → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F)
    (w : IndexSet F), (∀ j, IsRegularAt2 P.pt (t j)) → (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) →
      IsRegularAt2 P.pt f ∧ w.norm (P.value2 f) ≤ w.bound N'

def AffinePartitionOfUnity : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (U : V.X.affineOpens) (W : V.X → V.X.Opens),
  (∃ x, x ∈ U.1) → (∀ x, x ∈ W x) → ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K),
    (∀ a, ∀ y ∈ U.1, IsRegularAt2 y (g a) ∧ IsRegularAt2 y (c a) ∧ (IsUnitAt2 y (g a) → y ∈ W (x a))) ∧
    ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → IsRegularAt2 y f) →
      ∃ e : ℕ, ∀ y ∈ U.1, IsRegularAt2 y (g a ^ e * f)

def LocalWeilEquationBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (D : V.Divisor2) (l : V.LocalHeight2)
  (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), D.IsWeilFunction2 l → D.IsEquationOn2 U f →
  AffineCoordinates U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F),
    P.pt ∈ U.1 → P.pt ∉ D.support2 → (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (w.norm (P.value2 f))| ≤ Real.log (w.bound N')

def WeilFunctionFiniteSupport : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (D : V.Divisor2) (l : V.LocalHeight2),
  D.IsWeilFunction2 l → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ D.support2 →
    (l F P).support.Finite

def GenericProperClosedFacts : Prop := ∀ (k : Type) [Field k] (V : Variety2 k),
  (∀ Φ : Set V.K, Φ.Finite → 0 ∉ Φ → ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, IsUnitAt2 x f) ∧
  (∀ D : V.Divisor2, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.support2 ⊆ Z) ∧
  ∀ (ι : Type) [Finite ι] (Z : ι → Closeds V.X), (∀ i, Z i ≠ ⊤) → ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z'

def SumLogNormAbovePlacesBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (IndexSet k)), ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (T : Finset (IndexSet F)), (∀ w ∈ T, ∃ v ∈ S, w.IsCompatibleOver v) →
    ∑ w ∈ T, w.logNorm2 ≤ C * finrank k F

def BoundedFunctionsDimReduction : Prop := TranscendenceDenominatorExists → TraceIsBoundedPolynomial → BoundedFunctionsDimBound
def FiniteAtlasExistenceReduction : Prop := ExistsIntegralPrimitiveElement → AffineCoordinatesExist →
    RegularFractionOnAffine → LocalCoordDifferentialBasis → FiniteAtlasExistence
def BigByReduction : Prop := BoundedFunctionsDimBound → FiniteAtlasExistence → DualBasisAndAlgebraicRelations →
    ValuativeCenterExists → BigDivisorIsBigBy
def AdjoinBoundedReduction : Prop := ProductFormulaProperties → AdjoinBoundedValues
def LocalWeilBoundReduction : Prop := ProductFormulaProperties → AdjoinBoundedValues → AffinePartitionOfUnity → LocalWeilEquationBound
def WeilFiniteSupportReduction : Prop := ProductFormulaProperties → WeilFunctionFiniteSupport
def PlacesOverFiniteSetBound : Prop := ProductFormulaProperties → SumLogNormAbovePlacesBound
def AtlasMainInequalityReduction : Prop := ProductFormulaProperties → FiniteAtlasExistence → BigDivisorIsBigBy →
    DualBasisAndAlgebraicRelations → KaehlerRankEqDim → DetPairingExists →
  AdjoinBoundedValues → LocalWeilEquationBound → GenericProperClosedFacts → ∀ G₀, AtlasCoordinateBound G₀ → ∀ G,
    (SharpAtlasInequality G → boundedDegreeLocalHeightBound) ∧ (UniformAtlasInequality G → uniformExceptionalLocalHeightBound)
def MainInequalityConsequencesReduction : Prop := ProductFormulaProperties → WeilFunctionFiniteSupport →
    GenericProperClosedFacts → SumLogNormAbovePlacesBound →
  (boundedDegreeLocalHeightBound → boundedDegreeProximityBound ∧ boundedDegreeTruncatedCountBound) ∧
      (uniformExceptionalLocalHeightBound → fixedFieldProximityBound)

end ArithmeticCore.Complete2
