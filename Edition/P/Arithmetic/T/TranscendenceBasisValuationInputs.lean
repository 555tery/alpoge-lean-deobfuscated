/- Reading edition
Defines dual derivation bases, divisorial coordinate valuations and separable monic
generators over a transcendence basis, and states the valuation, integrality and
derivation-stability inputs needed to build derivation-stable valuation rings.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

abbrev ring (z : Fin n → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range z)

def isDualDerivationBasis (D : Fin n → Derivation ℚ K K) (z : Fin n → K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0

def isCoordinateDivisorialAt (h : ℕ) (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop :=
  ContainsCoords O z ∧ O.valuation (z i) < 1 ∧
    ∀ c : MvPolynomial (Fin n) ℤ, Bounded2 h c → ¬ X i ∣ c → O.valuation (aeval z c) = 1

def isCoordinateDivisorial (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop := ∀ h, isCoordinateDivisorialAt h O z i

def evalRelation (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : K := W.eval₂ (aeval z).toRingHom y

def IsGenerator2 (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  W.Monic ∧ evalRelation z y W = 0 ∧ evalRelation z y W.derivative ≠ 0 ∧ (gen fun o : Option (Fin n) => o.elim y z) = ⊤

def HasBoundedFieldGenerators (g : ℕ) (z : Fin n → K) : Prop := AlgebraicIndependent ℚ z ∧ n ≤ g ∧
  ∃ s ≤ g, ∃ w : Fin s → K, (∀ l, AlgOfSize2 g z (w l)) ∧ gen w = ⊤

def isDerivationStableRefinement (g : ℕ) (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (O O' : ValuationSubring K) : Prop :=
  IsDivisorial2 ℚ n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, AlgOfSize2 g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def TranscendenceBasisAlgSize : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  (∀ g, HasBoundedFieldGenerators g z → IsTranscendenceBasis ℚ z) ∧ (IsTranscendenceBasis ℚ z → ∀ x, ∃ h, AlgOfSize2 h z x)

def DerivativeUnitDrop : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), ContainsCoords O z → c ≠ 0 → Bounded2 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded2 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def ValuationIntegralityCriterion : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → isCoordinateDivisorialAt h O z i → AlgOfSize2 h z a → a ∈ O →
    ∃ b, IsIntegral (ring z) b ∧ IsIntegral (ring z) (b * a) ∧ O.valuation b = 1

def ValuationPowerRelation : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → isCoordinateDivisorialAt h O z i → AlgOfSize2 h z a → a ≠ 0 →
    (a ∈ O → z i ^ h / a ∈ O) ∧
      (O.valuation a < 1 → ∃ e c : ℕ, 0 < e ∧ 0 < c ∧ O.valuation a ^ e = O.valuation (z i) ^ c)

def ValuationDomination : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K) (i : Fin n),
  AlgebraicIndependent ℚ z → ContainsCoords O z → O.valuation (z i) < 1 → ∃ O' : ValuationSubring K, isCoordinateDivisorial O' z i ∧
    ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1

def CoordinateValuationProps : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → isCoordinateDivisorial O z i → IsDivisorial2 ℚ n O

def DivisorialDerivationGrowth : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → isDualDerivationBasis D z → isCoordinateDivisorial O z i → ∀ x,
    TensorValuationExtension.LogDerivBounded O True (z i • D i) x ∧ ∀ j, j ≠ i → TensorValuationExtension.LogDerivBounded O False (D j) x

def DerivativeClearsIntegralElements : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → IsGenerator2 z y W → ∀ b,
    IsIntegral (ring z) b → evalRelation z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def DerivationIntegralityFromGenerator : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n N : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)),
  IsTranscendenceBasis ℚ z → isDualDerivationBasis D z → isCoordinateDivisorial O z i → IsGenerator2 z y W →
  z i ^ N / evalRelation z y W.derivative ∈ O → (∀ k ≤ N + 1, (D i)^[k] y ∈ O) → ∀ j, ∀ x ∈ O, D j x ∈ O

def IteratedDerivatives : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g k : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)), isDualDerivationBasis D z →
  IsGenerator2 z y W → UnivariateCoefficientBound g W →
    QuotOfSize2 (30 * (g + k + 1) ^ 3) (fun o : Option (Fin n) => o.elim y z) ((D i)^[k] y) ∧
      QuotOfSize2 (4 * g) (fun o : Option (Fin n) => o.elim y z) (evalRelation z y W.derivative)

def DerivationDetCriterion : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (isDualDerivationBasis d u → ∀ i x, jacobianDet4 d (Function.update u i x) = d i x) ∧ (jacobianDet4 d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, isDualDerivationBasis D u ∧ ∀ u', jacobianDet4 d u' = jacobianDet4 D u' * jacobianDet4 d u)

variable (G : ℕ → ℕ)

def ScalarExtensionEquiv : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), HasBoundedFieldGenerators g z →
  AlgebraicIndependent ℚ z' → (∀ l, AlgOfSize2 g z (z' l)) → HasBoundedFieldGenerators (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (AlgOfSize2 h z x → AlgOfSize2 (G h) z' x) ∧ (AlgOfSize2 h z' x → AlgOfSize2 (G h) z x)

def BoundedGeneratorExistence : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n →
    K), HasBoundedFieldGenerators g z →
  ∃ y W, IsGenerator2 z y W ∧ UnivariateCoefficientBound (G g) W ∧ AlgOfSize2 (G g) z y

def DerivationStableValuation : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), HasBoundedFieldGenerators g z → isDualDerivationBasis D z →
      ContainsCoords O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, AlgOfSize2 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', isDerivationStableRefinement g z D O O'

def BoundedTensorSublattice : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), HasBoundedFieldGenerators g z → isDualDerivationBasis D z →
      ContainsCoords O z → c ≠ 0 → AlgOfSize2 g z c →
  O.valuation c < 1 → (∀ x ∈ O, AlgOfSize2 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', isDerivationStableRefinement g z D O O'

def LogDerivativeExtension : Prop := TensorValuationExtension.AlgebraicLogDerivativeControl →
    TensorValuationExtension.DerivationStatement → DivisorialDerivationGrowth
def DerivationIntegrality : Prop := TranscendenceBasisAlgSize → ValuationIntegralityCriterion → ValuationPowerRelation →
    DivisorialDerivationGrowth → DerivativeClearsIntegralElements → DerivationIntegralityFromGenerator
def ChangeOfTranscendenceBasis : Prop := TranscendenceBasisAlgSize → ∀ G G', Lift G G' → Size2.BoxEstimates G → ScalarExtensionEquiv G'
def EffectiveMonicRelation : Prop := TranscendenceBasisAlgSize → DualDerivationsExist → ∀ G G', Lift G G' →
    Size2.BoxEstimates G → Field.ChartDescentStatement G →
  BoundedGeneratorExistence G'
def IntegralityTransfer : Prop := TranscendenceBasisAlgSize → DerivativeUnitDrop → ValuationIntegralityCriterion →
    ValuationPowerRelation → ValuationDomination → CoordinateValuationProps → DerivationIntegralityFromGenerator →
  IteratedDerivatives → ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedGeneratorExistence G → DerivationStableValuation G'
def TrailingCoeffCriterion : Prop := DerivativeUnitDrop → DerivationDetCriterion → ∀ G G', Lift G G' →
    Size2.BoxEstimates G → ScalarExtensionEquiv G → DerivationStableValuation G →
  BoundedTensorSublattice G'

end ArithmeticCore.ProofSteps
