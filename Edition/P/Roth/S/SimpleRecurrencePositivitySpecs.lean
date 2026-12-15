/- Reading edition
Defines specification predicates and reduction interfaces for simple linear recurrence
positivity, covering torsion bounds, nondegenerate subsequences, dominant-circle sign
agreement, multiplicative relation bases, torus Laurent negativity gaps, and
computability.
-/

module
public import P.Roth.T.TorusApproximationAndHeightConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def TorsionOrderBoundSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ L : ℕ, 0 < L ∧
    L ≤ torsionBound2 (Module.finrank ℚ K) ∧ ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1

def SimpleRecurrenceExpSumSpec : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence2 k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (β γ : Fin k → K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective β ∧ (∀ j, β j ≠ 0) ∧ IntermediateField.adjoin ℚ (Set.range β) = ⊤ ∧
      (∀ j, scalarHeight (β j) ≤ H) ∧ formHeight2 β ≤ k * H ∧
      (∀ j, scalarHeight (γ j) ≤ recurrenceHeightConst k H) ∧ ∀ m, (u m : K) = ∑ j, γ j * β j ^ m

def NondegenerateSubsequenceSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k L hβ hγ : ℕ) (β γ : Fin k → K),
    Function.Injective β → (∀ j, β j ≠ 0) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) →
    (∀ j, scalarHeight (β j) ≤ hβ) → (∀ j, scalarHeight (γ j) ≤ hγ) → ∀ r : ℕ, r < L →
    ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ hasNondegenerateBases α ∧ (∀ s, e s ≠ 0) ∧
      (∀ s, scalarHeight (α s) ≤ L * hβ) ∧ (∀ s, scalarHeight (e s) ≤ k * (hγ + L * hβ + 1)) ∧
      ∀ m : ℕ, ∑ j, γ j * β j ^ (L * m + r) = ∑ s, e s * α s ^ m

def FormHeightComparisonSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K),
    formHeight2 x ≤ ∑ j, scalarHeight (x j) ∧ absoluteLogProjectiveHeight x ≤ formHeight2 x

def DominantSumInfinitelyNegSpec : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ) (R : ℝ), 0 < R → (∀ m, (modulusLayerSum e z R m).im = 0) →
    ∀ m₁, (modulusLayerSum e z R m₁).re < 0 → ∀ M : ℕ, ∃ m, M ≤ m ∧ (modulusLayerSum e z R m).re < 0

def DominantSumInfinitelyNegReduction : Prop := ArbitrarilyLateTorusReturns → DominantSumInfinitelyNegSpec

def DominantSignAgreementSpec (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h D : ℕ) (α e : Fin n → K),
    hasNondegenerateBases α → (∀ s, e s ≠ 0) → (∀ s, scalarHeight (α s) ≤ h) →
    (∀ s, scalarHeight (e s) ≤ h) → Real.log |(discr K : ℝ)| ≤ D →
    (∀ m, (powerSum (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0) →
    ∀ R : ℝ, (∃ s, ‖σ (α s)‖ = R) → (∀ s, ‖σ (α s)‖ ≤ R) →
    ∀ m, recursiveLayerBound A n (Module.finrank ℚ K) h D ≤ m →
      (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 ∧
      ((0 < (powerSum (fun s => σ (e s)) (fun s => σ (α s)) m).re ∧
          0 < (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m).re) ∨
        ((powerSum (fun s => σ (e s)) (fun s => σ (α s)) m).re < 0 ∧
          (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0))

def DominantSignAgreementReduction : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ, EmbeddingNormSeparation → RealPowerSumRadiusRestriction → BasicScalarHeightBounds → FormHeightComparisonSpec →
    InfinitePlaceExponentialSumBounds A → DominantSignAgreementSpec A

def MultiplicativeRelationBasisSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Fin n → K) (h : ℕ), (∀ j, μ j ≠ 0) →
    (∀ j, scalarHeight (μ j) ≤ h) →
    ∃ (r : ℕ) (b : Fin r → Fin n → ℤ),
      (∀ i j, |b i j| ≤ boxSizeBound n (Module.finrank ℚ K) h) ∧
      (∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b i j) ^ m = 1) ∧
      ∀ c : Fin n → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1) →
        ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)

def MultiplicativeRelationBasisReduction : Prop := SmallHeightImpliesTorsion → HeightAbsoluteLogFormula →
    BasicScalarHeightBounds → MultiplicativeRelationBasisSpec

def CriticalValueEigenmatrixSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, scalarHeight (c i) ≤ h) →
    ∃ A : Matrix (Fin s → Fin (2 * exponentRange s D₀)) (Fin s → Fin (2 * exponentRange s D₀)) (Polynomial K),
      (∀ a b, (A a b).natDegree ≤ monomialCountBound s D₀) ∧
      (∀ a b l, scalarHeight ((A a b).coeff l) ≤ coeffHeightBound s m D₀ h) ∧
      ∀ (u : ℂ) (x : Fin s → ℂ), (∀ j, x j ≠ 0) →
        (∀ j, x j ^ (exponentRange s D₀ : ℤ) - x j ^ (-(exponentRange s D₀ : ℤ)) =
          -u * ∑ i, (e i j : ℂ) * σ (c i) * monomialEval x (e i)) →
        ∀ a, ∑ b, ((A a b).map σ).eval u * monomialEval x (centeredIntegerVector (exponentRange s D₀) b) =
          laurentPolyEval (fun i => σ (c i)) e x * monomialEval x (centeredIntegerVector (exponentRange s D₀) a)

def UnboundedRootLeadingCoeffZeroSpec : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial ℂ)) (y₀ : ℂ),
    (∀ ε : ℝ, 0 < ε → ∀ U : ℝ, ∃ u y : ℂ, U ≤ ‖u‖ ∧ ‖y - y₀‖ < ε ∧
      ((polyCharPoly A).map (Polynomial.evalRingHom y)).eval u = 0) →
    (polyCharPoly A).leadingCoeff.eval y₀ = 0

def CharPolyHeightAndDegreeSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] (T hA : ℕ)
    (A : Matrix ι ι (Polynomial K)), (∀ a b, (A a b).natDegree ≤ T) →
    (∀ a b l, scalarHeight ((A a b).coeff l) ≤ hA) →
    (∀ i l, scalarHeight (((polyCharPoly A).coeff i).coeff l) ≤ determinantHeightBound (Fintype.card ι) T hA) ∧
      ∀ i, ((polyCharPoly A).coeff i).natDegree ≤ Fintype.card ι

def TorusLaurentNegativityGapSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, scalarHeight (c i) ≤ h) →
    (∀ x, IsOnUnitTorus x → (laurentPolyEval (fun i => σ (c i)) e x).im = 0) →
    (∀ x, IsOnUnitTorus x → 0 ≤ (laurentPolyEval (fun i => σ (c i)) e x).re) ∨
      ∃ x, IsOnUnitTorus x ∧ (laurentPolyEval (fun i => σ (c i)) e x).re ≤
        -1 / (nonvanishingDepth (Module.finrank ℚ K) s m D₀ h : ℝ)

def TorusLaurentNegativityGapReduction : Prop :=
  PerturbedTorusMinimumConditions → CriticalValueEigenmatrixSpec → UnboundedRootLeadingCoeffZeroSpec →
      CharPolyHeightAndDegreeSpec → NonzeroPolynomialRootLowerBound →
    BasicScalarHeightBounds → TorusLaurentNegativityGapSpec

def DominantSumNegativityWindowSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h : ℕ) (α e : Fin n → K) (R : ℝ),
    (∀ s, α s ≠ 0) → (∀ s, scalarHeight (α s) ≤ h) → (∀ s, scalarHeight (e s) ≤ h) →
    (∀ m, (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0) →
    (∃ m₁, (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) →
    ∀ N₀ : ℕ, ∃ m, N₀ ≤ m ∧ m < N₀ + dominantRootBound n (Module.finrank ℚ K) h ∧
      (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0

def DominantSumNegativityWindowReduction : Prop :=
  TorsionOrderBoundSpec → MultiplicativeRelationBasisSpec → BoundedTorusParametrization → QuantitativeTorusApproximation →
      TorusLaurentNegativityGapSpec →
    BasicScalarHeightBounds → DominantSumNegativityWindowSpec

def ThresholdAndFiniteComputableSpec : Prop :=
  ∀ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (C : ℕ × ℕ → ℕ), Computable A → Computable C →
    Computable₂ (zeroIndexBound (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))) ∧
      Computable₂ (totalZeroBound (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d)))

end ArithmeticCore.Roth2.Subspace2
