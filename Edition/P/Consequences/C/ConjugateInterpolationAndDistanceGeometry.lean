/- Reading edition
Formulates how interpolation, local counting and rational function height bounds yield
low-degree conjugate relations and infinite intersections of rational distance sets with
lines or circles.
-/

module
public import P.Consequences.R.RationalDistanceHeightAndOutlierReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.AuxiliaryLemmas

open NumberField IsDedekindDomain Module Polynomial StatementData

def linearFirstEval {F : Type} [Field F] (A B : F[X]) (z w : F) : F := z * A.eval w + B.eval w

def AuxiliaryAndRadicalToConcentration : Prop := SeparableGapPrincipleUniform → RadicalHeightBound → RationalDistanceConcentration

open scoped Classical in
def ConjugateRelationLocalCountBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F) (A B : F[X])
      (v : HeightOneSpectrum (𝓞 F)) (z : F),
    (∀ ρ ∈ pointsAndConjugates τ p, v.valuation F ρ ≤ 1) →
    (∀ ρ ∈ pointsAndConjugates τ p, ∀ ρ' ∈ pointsAndConjugates τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) →
    (∀ k, v.valuation F (A.coeff k) ≤ 1) → (∀ k, v.valuation F (B.coeff k) ≤ 1) →
    (∀ i, linearFirstEval A B (p i) (τ (p i)) = 0) →
    (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) →
    z ∉ pointsAndConjugates τ p → linearFirstEval A B z (τ z) ≠ 0 →
    (1 < v.valuation F z ∨ ∃ ρ ∈ pointsAndConjugates τ p, v.valuation F (z - ρ) < 1) →
    (1 : ℝ) ≤ (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
      ((∑ i, (numeratorMultiplicity v (z - p i) : ℝ)) + numeratorMultiplicity v (linearFirstEval A B z (τ z))) / 2 +
      ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

open scoped Classical in
def ConjugateRelationTruncCountBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ (M : ℕ) (p : Fin M → F) (A B : F[X]),
      (∀ i, linearFirstEval A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ pointsAndConjugates τ p →
          linearFirstEval A B z (τ z) ≠ 0 →
          truncCount2 (distinctMinpolyProduct p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (linearFirstEval A B z (τ z))) / 2 +
              ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, ht (z - ρ) + C

def LocalToConjugateTruncCount : Prop :=
  ConjugateRelationLocalCountBound → PrimeLogHeightBounds → NumeratorSupportHeightBound → DenominatorSupportHeightBound →
      QuadraticMinpolyProductFactorization →
    ConjugateRelationTruncCountBound

def LinearFirstEvalHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]) (n : ℕ), A.natDegree ≤ n →
    B.natDegree ≤ n → ∃ c : ℝ, ∀ z w : F, ht (linearFirstEval A B z w) ≤ ht z + n * ht w + c

open scoped Classical in
def HeightBoundOffConjugateRelation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, HasRationalSquareNormDifferences τ T →
      ∀ (M n : ℕ) (p : Fin M → F) (A B : F[X]), Function.Injective p → (∀ i, p i ∈ T) →
        n + 8 ≤ M → A.natDegree ≤ n → B.natDegree ≤ n →
          (∀ i, linearFirstEval A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z ∈ T,
            z ∉ pointsAndConjugates τ p → linearFirstEval A B z (τ z) ≠ 0 → ht z ≤ C

def ConjugateHeightBoundAssembly : Prop :=
  AllQuadraticFieldsSatisfy → ConjugateRelationTruncCountBound → LinearFirstEvalHeightBound →
      QuadraticMinpolyProductFactorization → HeightAutomorphismInvariant →
    HeightSubBound → HeightNonneg → HeightBoundOffConjugateRelation

def LinearFirstInterpolation : Prop :=
  ∀ (K : Type) [Field K] (M n : ℕ) (periodPoints2 : Fin M → K × K), M < 2 * (n + 1) →
    ∃ A B : K[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ n ∧ B.natDegree ≤ n ∧
      ∀ i, linearFirstEval A B (periodPoints2 i).1 (periodPoints2 i).2 = 0

def InfiniteCoprimeConjugateRelation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, HasRationalSquareNormDifferences τ T → T.Infinite →
      ∃ A B : F[X], A ≠ 0 ∧ IsCoprime A B ∧ {z ∈ T | linearFirstEval A B z (τ z) = 0}.Infinite

def InterpolationToInfiniteRelation : Prop :=
  LinearFirstInterpolation → HeightBoundOffConjugateRelation → InfiniteCoprimeConjugateRelation

def DegreeBoundedBezout : Prop :=
  ∀ (K : Type) [Field K] (A B : K[X]) (n : ℕ), IsCoprime A B → 1 ≤ n →
    max A.natDegree B.natDegree = n → ∃ u v : K[X], u * A + v * B = 1 ∧
      u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1

def RationalFunctionHeightLowerBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]), IsCoprime A B → ∃ c : ℝ, ∀ w : F,
    A.eval w ≠ 0 → (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + c

def BezoutToRationalHeightBound : Prop := DegreeBoundedBezout → RationalFunctionHeightLowerBound

def InfiniteRelationDegreeAtMostOne : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (A B : F[X]), A ≠ 0 →
    IsCoprime A B → {z ∈ T | linearFirstEval A B z (τ z) = 0}.Infinite →
      A.natDegree ≤ 1 ∧ B.natDegree ≤ 1

def RationalHeightToRelationDegree : Prop := RationalFunctionHeightLowerBound → HeightAutomorphismInvariant →
    InfiniteRelationDegreeAtMostOne

def BilinearLocusToLineOrCircle : Prop :=
  ∀ (S : Set ℂ) (a b α β γ δ : ℂ), a ≠ 0 → (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) →
    {z ∈ S | α * (a * z + b) * starRingEnd ℂ (a * z + b) + β * (a * z + b) +
      γ * starRingEnd ℂ (a * z + b) + δ = 0}.Infinite →
      (∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧ (S ∩ complexLine a' b' c').Infinite) ∨
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def ComplexInfiniteLineOrCircle : Prop :=
  ∀ S : Set ℂ, HasRationalComplexDistances S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ complexLine a b c).Infinite) ∨
      ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def ComplexLineOrCircleAssembly : Prop :=
  CollinearOrImaginaryQuadraticSimilarity → InfiniteCoprimeConjugateRelation → InfiniteRelationDegreeAtMostOne →
      BilinearLocusToLineOrCircle →
    ComplexInfiniteLineOrCircle

def ComplexToEuclideanLineOrCircle : Prop := ComplexInfiniteLineOrCircle → EuclideanInfiniteLineOrCircle

end ArithmeticResults.AuxiliaryLemmas
