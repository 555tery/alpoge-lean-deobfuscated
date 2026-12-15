/- Reading edition
Defines bounds for algebraic sizes, derivative growth, factorization, specialization,
logarithmic Jacobians, and kernel series expansions, together with reductions connecting
these estimates.
-/

module
public import P.Vojta.S.SpecializationAndVolumeBounds
public import P.Vojta.S.SharpDiscriminantHeightCompatibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.HeightTransfer2
open StatementData NumberField MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.TensorValuationExtension ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Compatibility
open Fintype (card)
variable (G : ℕ → ℕ)

def BoundedAlgebraicElementCount : Prop := ∀ (E : IndependentParameterField) (g : ℕ), card E.τ ≤ g →
  {f | AlgOfSize2 g E.y f}.Finite ∧ {f | AlgOfSize2 g E.y f}.ncard ≤ G g

def AlgebraicRootSizeBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (P : Polynomial E.K) (x : E.K), card E.τ ≤ g → P ≠ 0 → P.natDegree ≤ g →
  (∀ k, AlgOfSize2 g E.y (P.coeff k)) → P.eval x = 0 → AlgOfSize2 (G g) E.y x

def MinimalPolynomialSizeBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (x : E.K), E.StructuralData g c →
  AlgOfSize2 g E.y x → IsAlgebraic (gen c) x →
    (minpoly (gen c) x).natDegree ≤ G g ∧ ∀ k, AlgOfSize2 (G g) E.y ((minpoly (gen c) x).coeff k : E.K)

def DerivativeGrowthOnSizedElements (E : IndependentParameterField) (O : ValuationSubring E.K) (strict : Prop) (D : Derivation ℚ E.K E.K) (L : Set E.K) (g : ℕ) :
    Prop := ∀ f ∈ L, AlgOfSize2 g E.y f → LogDerivBounded O strict D f

def AlgebraicDerivativeGrowthBound : Prop := ∀ (E : IndependentParameterField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.StructuralData g c → ∀ strict D, DerivativeGrowthOnSizedElements E O strict D (gen c) (G g) →
    DerivativeGrowthOnSizedElements E O strict D {x | IsAlgebraic (gen c) x} g

def BoundedGeneratorFactorization : Prop := ∀ (E : IndependentParameterField) [IsAlgClosed E.K] (g : ℕ) (γ : Type) [Fintype γ] (c : Option γ → E.K) (f : E.K),
  E.StructuralData g c → f ∈ gen c → f ≠ 0 → AlgOfSize2 g E.y f →
    ∃ (a : E.K) (R : Finset E.K) (n : E.K → ℤ), f = a * ∏ b ∈ R, (c none - b) ^ n b ∧ IsAdmissible8 (G g) E.y R ∧
      AlgOfSize2 (G g) E.y a ∧ IsAlgebraic (gen (c ∘ some)) a ∧
      ∀ b ∈ R, IsAlgebraic (gen (c ∘ some)) b ∧ (n b).natAbs ≤ G g

def TranscendentalDerivationExtension : Prop := ∀ (E : IndependentParameterField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : Option γ → E.K), E.StructuralData g c → Transcendental (gen (c ∘ some)) (c none) → ∀ strict D,
    DerivativeGrowthOnSizedElements E O strict D {x | IsAlgebraic (gen (c ∘ some)) x} (G g) →
      ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen (c ∘ some), D' x = D x) ∧ DerivativeGrowthOnSizedElements E O strict D' (gen c) g

def GlobalDerivationExtension : Prop := ∀ (E : IndependentParameterField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.StructuralData g c → ∀ strict D, DerivativeGrowthOnSizedElements E O strict D (gen c) (G g) →
    ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D' x = D x) ∧ DerivativeGrowthOnSizedElements E O strict D' Set.univ g

def ValuationToAbsoluteValueTransfer : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.StructuralData g a → E.StructuralData g b → (∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
    (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (b k))) →
  ∀ (F : Type) [Field F] [CharZero F] (z : RationalPoint2 E.K F) (w : AbsoluteValue F ℝ), ContainsAlgebraicElementsOfSize (G g) E.y z →
    (∀ i, w (z.val (a i)) ≤ 1) → ∃ N ≤ G g, 0 < N ∧ ∃ k, w (N : F) ≤ archimedeanFactor2 w (G g) * w (z.val (b k))

def LocalLogJacobianLowerBound : Prop := ∀ (X : GaussianRayAgreement) (g b : ℕ) (J : ℝ) (ξ : Fin X.s → X.K) (D : Fin X.s → Derivation ℚ X.K X.K)
  (t : Fin b → X.K), X.Admissible4 g (G g) J → relativeDerivationSpace X.κ D ξ → X.IndependentVerticalDerivations g D → (∀ i, AlgOfSize2 g X.y (ξ i)) →
  AlgebraicIndependent X.κ t → (∀ k, AlgOfSize2 g X.y (t k)) → ∀ w, ∃ (τ : Fin b → X.K) (B : Fin b → Fin X.s),
    (∀ k, τ k ∈ adjoinParameters X.κ t ∧ AlgOfSize2 (G g) X.y (τ k)) ∧ 1 ≤ G g * placeNorm w (X.z.val (logJacobianDet (D ∘ B) τ)) ∧
    ∀ q : Nat.Primes, w = some q → G g < q → 1 ≤ placeNorm w (X.z.val (logJacobianDet (D ∘ B) τ)) ∧
      ((∀ i, placeNorm w (X.z.val (ξ i)) = 1) →
        1 < placeNorm w (X.z.val (logJacobianDet (D ∘ B) τ)) ∨ ∀ k, placeNorm w (X.z.val (τ k)) = 1)

def TowerMatchesFrame (X : GaussianRayAgreement) {K₁ : Type} [Field K₁] [CharZero K₁] [Algebra X.K K₁] (𝒯 : TowerConstants2 X.K K₁ X.s) : Prop :=
  𝒯.κ = X.κ ∧ 𝒯.T = X.T

def UniformKernelSeriesExpansion : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstants2 X.K K₁ X.s), X.Size2 g → TowerMatchesFrame X 𝒯 → ∃ (Φ : Finset X.K) (N : ℕ), 0 < N ∧ N ≤ G g ∧ IsAdmissible8 (G g) X.y Φ ∧
    (∀ f ∈ Φ, f ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K₁ F),
      ContainsAlgebraicElementsOfSize (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ x, AlgOfSize2 g (algebraMap X.K K₁ ∘ X.y) x →
      LocalCoefficientRepresentationBounds N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap X.K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap X.K K₁ f) / algebraMap X.K K₁ f)

def UnitPreferredMaximizer : Prop := ∀ (F Ξ : Type) [Field F] [Fintype Ξ] (w : AbsoluteValue F ℝ) (t : ℕ) (x : Ξ → F)
  (j : (Fin t → Ξ) → F), j ≠ 0 → ∃ τ : Fin t → Ξ, j τ ≠ 0 ∧ ∀ a f, w (j (Function.update τ a f)) ≤ w (j τ) ∧
    (w (x f) = 1 → w (x (τ a)) ≠ 1 → w (j (Function.update τ a f)) < w (j τ))

def AlgebraicSizeCountReduction : Prop := ∀ G G', Lift G G' → BoundedAlgebraicElementCount G'
def HeightTransferFromBoxEstimates : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → AlgebraicRootSizeBound G'
def MinimalPolynomialSizeReduction : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → MinimalPolynomialSizeBound G'
def AlgebraicDerivativeGrowthReduction : Prop := valuationSubringPrinciple → valuationRootStatement → ValuationSubringEstimate → ∀ G G', IteratedLift 1 G G' → Size2.BoxEstimates G →
  AlgebraicRootSizeBound G → MinimalPolynomialSizeBound G → AlgebraicDerivativeGrowthBound G'
def GeneratorFactorizationReduction : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → AlgebraicRootSizeBound G → BoundedGeneratorFactorization G'
def TranscendentalExtensionReduction : Prop := LogJacobianBounds.DualDerivationsExist2 → ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → AlgebraicRootSizeBound G →
  BoundedGeneratorFactorization G → TranscendentalDerivationExtension G'
def GlobalDerivationExtensionReduction : Prop := ∀ G G', IteratedLift 1 G G' → AlgebraicDerivativeGrowthBound G → TranscendentalDerivationExtension G → GlobalDerivationExtension G'
def AbsoluteValueTransferReduction : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → LabelHeightStatement G → ValuationToAbsoluteValueTransfer G'
def LocalLogJacobianReduction : Prop := LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality → DerivationStatement → UnitPreferredMaximizer →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → GlobalDerivationExtension G → ValuationToAbsoluteValueTransfer G → LocalLogJacobianLowerBound G'
def KernelSeriesExpansionReduction : Prop := LogJacobianBounds.DerivationBasisExtensionality → DerivationStatement → UnitPreferredMaximizer → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  BoundedAlgebraicElementCount G → AlgebraicDerivativeGrowthBound G → ValuationToAbsoluteValueTransfer G → UniformKernelSeriesExpansion G'

end ArithmeticCore.V.Main7.HeightTransfer2
