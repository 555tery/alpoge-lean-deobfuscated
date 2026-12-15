/- Reading edition
Defines quantitative conditions on transcendence bases, valuation refinements, triangular
coordinate shifts and logarithmic Jacobians, together with implications connecting these
conditions.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.ProofSteps
open Fintype (card)

structure AlgSizeClosureProperties (a : ℕ) (G : ℕ → ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop where
  quot : ∀ (g : ℕ) (ι : Type) [Fintype ι] (w : ι → K) (x : K), card ι ≤ (a + 2) ^ 2 → (∀ l, AlgOfSize2 g z (w l)) →
    QuotOfSize2 g w x → AlgOfSize2 (G g) z x
  base : ∀ (g : ℕ) (ι : Type) [Fintype ι] (y : ι → K) (x : K), AlgebraicIndependent ℚ y → (∀ l, AlgOfSize2 g z (y l)) →
    AlgOfSize2 g z x → IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x → AlgOfSize2 (G g) y x
  det : ∀ (g : ℕ) (M : Matrix (Fin n) (Fin n) K), (∀ i j, AlgOfSize2 g z (M i j)) → AlgOfSize2 (G g) z M.det
  deriv : ∀ (g : ℕ) (D : Derivation ℚ K K) (x : K), (∀ i, AlgOfSize2 g z (D (z i))) → AlgOfSize2 g z x →
    AlgOfSize2 (G g) z (D x)

structure ShiftChainCondition (a : ℕ) (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  pow_four_le : ∀ b, (a + b + 2) ^ 4 ≤ G b
  independence3 : Size2.ArithmeticSizeBounds G
  field : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IsTranscendenceBasis ℚ z → n ≤ a →
    AlgSizeClosureProperties a G z
  root : Lang2.ImplicitDerivativeHeightBound G
  height : QuotientHeightBound G

def ForwardStep (a : ℕ) (G G' : ℕ → ℕ) : Prop := ShiftChainCondition a G ∧ ∀ b, G^[99] b ≤ G' b

def HasBoundedFieldGenerators2 (a g : ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop :=
  IsTranscendenceBasis ℚ z ∧ n ≤ a ∧ ∃ s ≤ a, ∃ w : Fin s → K, (∀ l, AlgOfSize2 g z (w l)) ∧ gen w = ⊤

def IsBoundedCoordinateBasis (a : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  IsTranscendenceBasis ℚ (P.x ∘ T) ∧ P.n ≤ a ∧ P.M + 1 ≤ a

def importedIsModel {M ι : Type} [Field M] [CharZero M] (O : ValuationSubring M) (S : Set M) (ξ : ι → M)
    (R : Subalgebra ℚ M) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ S, s ∈ O → s ∈ R) ∧ ∀ D : Derivation ℚ M M, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
    (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ S, IsIntegral R (D s / s)

def TriangularAlgOfSize (s : ℕ) {M : Type} [Field M] {n : ℕ} (t α : Fin n → M) : Prop :=
  ∀ i, AlgOfSize2 s (fun j : Set.Iio i => t j) (α i)

def BoundedAlgebraicElementCount : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (g : ℕ) (y : τ → K), AlgebraicIndependent ℚ y →
  {f | AlgOfSize2 g y f}.Finite ∧ {f | AlgOfSize2 g y f}.ncard ≤ 2 ^ (g + 2) ^ (card τ + 3)

def ValuationPivot : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (n s : ℕ) (t α : Fin n → M)
  (D : Fin n → Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → AlgebraicIndependent ℚ t → isDualDerivationBasis D t →
  TriangularAlgOfSize s t α → LogJacobianBounds.logJacobian2 D (t - α) ≠ 0 ∧ ∃ p : Fin n → MvPolynomial (Fin n) ℤ,
    (∀ i, Bounded2 (s * s + s) (p i)) ∧
      O.valuation (LogJacobianBounds.logJacobian2 D (t - α)) ≤ O.valuation (LogJacobianBounds.logJacobian2 D fun i => aeval t (p i))

variable (a : ℕ) (G : ℕ → ℕ)

def ScalarExtensionEquiv : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), HasBoundedFieldGenerators2 a g z →
  AlgebraicIndependent ℚ z' → (∀ l, AlgOfSize2 g z (z' l)) → HasBoundedFieldGenerators2 a (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (AlgOfSize2 h z x → AlgOfSize2 (G h) z' x) ∧ (AlgOfSize2 h z' x → AlgOfSize2 (G h) z x)

def BoundedGeneratorExistence : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), HasBoundedFieldGenerators2 a g z →
  ∃ y W, IsGenerator2 z y W ∧ UnivariateCoefficientBound (G g) W ∧ AlgOfSize2 (G g) z y

def DerivationStableValuation : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), HasBoundedFieldGenerators2 a g z → isDualDerivationBasis D z → ContainsCoords O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, AlgOfSize2 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', isDerivationStableRefinement g z D O O'

def BoundedTensorSublattice : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), HasBoundedFieldGenerators2 a g z → isDualDerivationBasis D z → ContainsCoords O z → c ≠ 0 → AlgOfSize2 g z c →
  O.valuation c < 1 → (∀ x ∈ O, AlgOfSize2 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', isDerivationStableRefinement g z D O O'

def ValuationUnitImprovement : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), IsBoundedCoordinateBasis a P T → isUnitStepSetup g P T e t b → ContainsCoords O t →
  IsFrame2 g P T u → (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.logJacobian2 u ^ e) ∨
    ∃ u', IsFrame2 (G g) P T u' ∧ (∀ l, O.valuation (u' l) = 1) ∧
      O.valuation (P.logJacobian2 u) < O.valuation (P.logJacobian2 u')

def AlgebraicClosureModelStep : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [Fintype γ] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M) (e : γ → Fin n) (ξ : ι → M) (R : Subalgebra ℚ M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t →
  n ≤ a → Function.Injective e → importedIsModel O {x | QuotOfSize2 (G g) (t ∘ e) x} ξ R →
    ∃ R', importedIsModel O {x | AlgOfSize2 g (t ∘ e) x} ξ R'

def TranscendentalModelStep : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [IsAlgClosed M] [Fintype γ] (O : ValuationSubring M)
  (g : ℕ) (c : Option γ → M) (ξ : ι → M) (R : Subalgebra ℚ M), AlgebraicIndependent ℚ c →
  importedIsModel O {x | AlgOfSize2 (G g) (c ∘ some) x} ξ R → ∃ α R', AlgOfSize2 (G g) (c ∘ some) α ∧
    importedIsModel O {x | QuotOfSize2 g c x} (fun o : Option ι => o.elim (c none - α) ξ) R'

def TriangularShiftModelExistence : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t → n ≤ a →
    ∃ α R, TriangularAlgOfSize (G g) t α ∧ importedIsModel O {x | AlgOfSize2 g t x} (t - α) R

def DivisorialJacobianSetup (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s n : ℕ} (t : Fin s → P.K)
    (b : Fin n → P.K) : Prop :=
  PairBounded2 g P T ∧ ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T ∧ e ≤ g ∧ (∀ j, AlgOfSize2 g (P.x ∘ T) (t j)) ∧
    (∀ i, AlgOfSize2 g (P.x ∘ T) (b i)) ∧ (∃ i, b i ≠ 0) ∧ ∀ O : ValuationSubring P.K, IsDivisorial2 ℚ P.n O →
      ContainsCoords O t → ∃ u i, 1 ≤ O.valuation (b i * P.logJacobian2 u ^ e)

def BoundedFrameJacobianCriterion : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s n : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), IsBoundedCoordinateBasis a P T → DivisorialJacobianSetup g P T e t b → ∀ O : ValuationSubring P.K, ContainsCoords O t →
    ∃ u i, IsFrame2 (G g) P T u ∧ 1 ≤ O.valuation (b i * P.logJacobian2 u ^ e)

def ChangeOfTranscendenceBasis : Prop := ∀ a G G', ForwardStep a G G' → ScalarExtensionEquiv a G'
def EffectiveMonicRelation : Prop := ∀ a G G', ForwardStep a G G' → BoundedGeneratorExistence a G'
def IntegralityTransfer : Prop := DerivativeUnitDrop → ValuationIntegralityCriterion → ValuationPowerRelation → ValuationDomination → CoordinateValuationProps → DerivationIntegralityFromGenerator →
  IteratedDerivatives → ∀ a G G', ForwardStep a G G' → BoundedGeneratorExistence a G → DerivationStableValuation a G'
def TrailingCoeffCriterion : Prop := DerivativeUnitDrop → DerivationDetCriterion → ∀ a G G', ForwardStep a G G' → ScalarExtensionEquiv a G → DerivationStableValuation a G → BoundedTensorSublattice a G'
def ValuationJacobianBound : Prop := DerivationDetCriterion → ∀ a G G', ForwardStep a G G' → ScalarExtensionEquiv a G → BoundedTensorSublattice a G → ValuationUnitImprovement a G'
def CriterionToClosureStep : Prop := (EffectiveDerivationBounds.IntegralLogDerivCriterion fun _ _ _ _ => True) → BoundedAlgebraicElementCount → ∀ a G G', ForwardStep a G G' →
  AlgebraicClosureModelStep a G'
def TranscendentalStepExtension : Prop := BoundedAlgebraicElementCount → ∀ a G G', ForwardStep a G G' → TranscendentalModelStep G'
def TriangularModelConstruction : Prop := ∀ a G G', ShiftChainCondition a G → (∀ b, G^[2 * a + 1] b ≤ G' b) → AlgebraicClosureModelStep a G → TranscendentalModelStep G →
  TriangularShiftModelExistence a G'
def PoleClearingStep : Prop := TensorValuationExtension.DerivationStatement → DerivationDetCriterion → IdealSheafHeightBounds.DivisorialPoleValuationExists → ValuationPivot → ∀ a G G', ForwardStep a G G' →
  TriangularShiftModelExistence a G → BoundedFrameJacobianCriterion a G'

end ArithmeticCore.EffectiveTranscendence
