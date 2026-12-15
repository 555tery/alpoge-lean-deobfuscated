/- Reading edition
Defines uniform bounds and their computable variants for Diophantine approximation, unit
and norm equations, integer zero sums, exponential polynomials and number field
discriminants.
-/

module
public import P.Roth.S.SubspaceStatementsZilberPinkCopy
public import P.Roth.S.SubspaceAndRadicalBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def formHeightWithDiscriminant (α : Fin n → K) : ℝ := 1 + formHeight2 α + Real.log |(discr K : ℝ)|

def IntegerLinearFormLowerBound (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : Fin n → F)
    (x : Fin n → ℤ), ∑ i, σ (α i) * (x i : ℂ) ≠ 0 →
      Real.exp (-((A : ℝ) * formHeightWithDiscriminant α)) * intSupNorm x ^ (-((n : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖∑ i, σ (α i) * (x i : ℂ)‖

def UniformCountingBoundExistence : Prop := ∀ n d t : ℕ, ∃ A : ℕ, IntegerLinearFormLowerBound n d t A
def UniformCountingBounds (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, IntegerLinearFormLowerBound n d t (A n d t)
def ComputableUniformCountingBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ UniformCountingBounds fun n d t => A (n, d, t)

def distanceToNearestInteger (r : ℝ) : ℝ := |r - round r|

def simultaneousProductLowerBound (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℝ) (α : Fin n → F),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
      Real.exp (-((A : ℝ) * formHeightWithDiscriminant α)) ≤
        |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distanceToNearestInteger (q * σ (α i))

def SimultaneousProductBoundExistence : Prop := ∀ n d t : ℕ, ∃ A : ℕ, simultaneousProductLowerBound n d t A
def SimultaneousProductBounds (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, simultaneousProductLowerBound n d t (A n d t)
def ComputableSimultaneousProductBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ SimultaneousProductBounds fun n d t => A (n, d, t)

def rootApproximationLowerBound (k d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : F)
    (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ β : ℂ, Polynomial.aeval β P = 0 → β ≠ σ α →
      Real.exp (-((A : ℝ) * formHeightWithDiscriminant ![α])) *
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖σ α - β‖

def RootApproximationBoundExistence : Prop := ∀ k d t : ℕ, ∃ A : ℕ, rootApproximationLowerBound k d t A
def RootApproximationBounds (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ k d t : ℕ, rootApproximationLowerBound k d t (A k d t)
def ComputableRootApproximationBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ RootApproximationBounds fun k d t => A (k, d, t)

def isUnitOutside (T : Finset (FinitePlace K)) (x : K) : Prop := x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ T → v x = 1

def unitEquationHeightBound (n d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (T : Finset (FinitePlace K))
    (a x : Fin n → K), (∀ i, isUnitOutside T (x i)) → ∑ i, a i * x i = 1 →
      (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      formHeight2 x ≤ A * (1 + formHeight2 a + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T))

def UnitEquationBoundExistence : Prop := ∀ n d : ℕ, ∃ A : ℕ, unitEquationHeightBound n d A
def UnitEquationHeightBounds (A : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, unitEquationHeightBound n d (A n d)
def ComputableUnitEquationHeightBounds : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ UnitEquationHeightBounds fun n d => A (n, d)

def primeRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def primitiveZeroSumRadicalBound (n A : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i ≠ 0) →
      ∀ i, |(a i : ℝ)| ≤ (2 * (primeRadical (∏ j, (a j).natAbs) : ℝ)) ^ A

def ZeroSumRadicalBoundExistence : Prop := ∀ n : ℕ, ∃ A : ℕ, primitiveZeroSumRadicalBound n A
def ZeroSumRadicalBounds (A : ℕ → ℕ) : Prop := ∀ n : ℕ, primitiveZeroSumRadicalBound n (A n)
def ComputableZeroSumRadicalBounds : Prop := ∃ A : ℕ → ℕ, Computable A ∧ ZeroSumRadicalBounds A

def hasRestrictedSubfieldMultiples {r : ℕ} (μ : Fin r → K) : Prop :=
  ∀ (L : IntermediateField ℚ K) (c : K), c ≠ 0 → (∀ l ∈ L, c * l ∈ Submodule.span ℚ (Set.range μ)) →
    L = ⊥ ∨ (Module.finrank ℚ L = 2 ∧ ∀ φ : L →+* ℂ, ∃ l : L, φ l ≠ starRingEnd ℂ (φ l))

def normFormSolutionBound (r d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ μ : Fin r → 𝓞 K,
    LinearIndependent ℚ (fun j => (μ j : K)) → hasRestrictedSubfieldMultiples (fun j => (μ j : K)) →
    ∀ (z : Fin r → ℤ) (m : ℤ), m ≠ 0 → Algebra.norm ℚ (∑ j, (z j : K) * μ j) = m →
      Real.log (intSupNorm z) ≤
        A * (1 + formHeight2 (fun j => (μ j : K)) + Real.log |(discr K : ℝ)| + Real.log |(m : ℝ)|)

def NormFormBoundExistence : Prop := ∀ r d : ℕ, ∃ A : ℕ, normFormSolutionBound r d A
def NormFormSolutionBounds (A : ℕ → ℕ → ℕ) : Prop := ∀ r d : ℕ, normFormSolutionBound r d (A r d)
def ComputableNormFormSolutionBounds : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ NormFormSolutionBounds fun r d => A (r, d)

def exponentialPolynomialHeight (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  formHeight2 α + ∑ i, formHeight2 (fun j : Fin (e + 1) => (P i).coeff j)

def hasNondegenerateBases (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1

def exponentialPolynomialZeroBound (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    hasNondegenerateBases α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|)

def ExponentialZeroBoundExistence : Prop := ∀ n e d : ℕ, ∃ A : ℕ, exponentialPolynomialZeroBound n e d A
def ExponentialPolynomialZeroBounds (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, exponentialPolynomialZeroBound n e d (A n e d)
def ComputableExponentialZeroBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ExponentialPolynomialZeroBounds fun n e d => A (n, e, d)

def infinitePlaceExponentialSumBound (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    hasNondegenerateBases α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
      (A : ℝ) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) ≤ k → ∀ (w : InfinitePlace K) (i : Fin n),
      (P i).eval (k : K) ≠ 0 →
      w (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * absoluteLogProjectiveHeight α) ≤ w (∑ j, (P j).eval (k : K) * α j ^ k)

def InfinitePlaceSumBoundExistence : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, infinitePlaceExponentialSumBound n e d t A
def InfinitePlaceExponentialSumBounds (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d t : ℕ, 2 ≤ n →
    infinitePlaceExponentialSumBound n e d t (A n e d t)
def ComputableInfinitePlaceSumBounds : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ InfinitePlaceExponentialSumBounds fun n e d t => A (n, e, d, t)

def finitePlaceExponentialSumBound (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    hasNondegenerateBases α → (∀ i, (P i).natDegree ≤ e) → ∀ (v : FinitePlace K) (k : ℕ),
      (A : ℝ) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)| +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ k → ∀ i : Fin n,
      (P i).eval (k : K) ≠ 0 →
      v (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * absoluteLogProjectiveHeight α) ≤ v (∑ j, (P j).eval (k : K) * α j ^ k)

def FinitePlaceSumBoundExistence : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, finitePlaceExponentialSumBound n e d t A
def FinitePlaceExponentialSumBounds (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n e d t : ℕ, 2 ≤ n → finitePlaceExponentialSumBound n e d t (A n e d t)
def ComputableFinitePlaceSumBounds : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ FinitePlaceExponentialSumBounds fun n e d t => A (n, e, d, t)

def weightedZeroSumHeightBound (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ a x : Fin (n + 1) → K, (∀ i, a i ≠ 0) → ∑ i, a i * x i = 0 →
      NoVanishingSubsum (fun i => a i * x i) →
      absoluteLogProjectiveHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical2 (fun i => a i * x i) +
        A * (1 + Real.log |(discr K : ℝ)| + absoluteLogProjectiveHeight a)

def WeightedZeroSumBoundExistence : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, weightedZeroSumHeightBound n d t A
def WeightedZeroSumHeightBounds (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → weightedZeroSumHeightBound n d t (A n d t)
def ComputableWeightedZeroSumBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ WeightedZeroSumHeightBounds fun n d t => A (n, d, t)

def generatorDiscriminantBound (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ → Real.log |(discr F : ℝ)| ≤ C * (1 + formHeight2 α)

def GeneratorDiscriminantBoundExistence : Prop := ∀ n d : ℕ, ∃ C : ℕ, generatorDiscriminantBound n d C
def GeneratorDiscriminantBounds (C : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, generatorDiscriminantBound n d (C n d)
def ComputableGeneratorDiscriminantBounds : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ GeneratorDiscriminantBounds fun n d => C (n, d)

end ArithmeticCore.Roth2.Subspace2
