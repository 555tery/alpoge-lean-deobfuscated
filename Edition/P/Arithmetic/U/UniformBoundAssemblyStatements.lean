/- Reading edition
Defines size-minimal normalized maps and states the weak height inequality, large
cross-ratio sums for minimal maps, the minimal-case reduction, and the assembled uniform
bound over each number field.
-/

module
public import P.Arithmetic.B.BasicPreperiodicProperties
public import P.Arithmetic.C.CrossRatioHeightInequality
public import P.Arithmetic.C.CrossRatioHeightSumUpperBound
public import P.Arithmetic.H.HeightAndFinitenessInputs
public import P.Arithmetic.P.PreperiodicConfigurationRadicalBound
public import P.Arithmetic.B.BoundedFibersAndGenericSequences

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def isSizeMinimal {F : Type} [Field F] [NumberField F] {δ : ℕ} (f : HomogeneousMap2 F δ) : Prop :=
  f.PreperiodicAtStandardPoints ∧ ∀ g M, f.IsConjugateBy g M → g.PreperiodicAtStandardPoints → f.size ≤ g.size

def WeakCrossRatioHeightInequality : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), isMultihomogeneousNonzero G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwiseNonproportional x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (cyclicDeterminantInverse x) ≤ badPrimeConductor x + ε * crossRatioHeightSum x + C * (1 + log |(discr F : ℝ)|)

def PairHeightImpliesWeakInequality : Prop := StatementData.PairHeightConjecture → WeakCrossRatioHeightInequality

def LargeCrossRatioSumForMinimal : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ),
    isSizeMinimal f → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.isPreperiodic (u i)) →
      (∀ s, pairwiseNonproportional (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ crossRatioHeightSum (choice f u s)

def UniformBoundOverField (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : HomogeneousMap2 F δ, f.preperiodicCountAtMost B

def MinimalCaseSuffices : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : HomogeneousMap2 F δ, isSizeMinimal f → f.preperiodicCountAtMost B) → UniformBoundOverField F

def UniformBoundAssembly : Prop :=
  LiftNonvanishing → PreperiodicScaleInvariant → PreperiodicForwardInvariant → BoundFromAffineCount →
      WeakCrossRatioHeightInequality → CrossRatioHeightSumBound →
    MinimalCaseSuffices → PreperiodicHeightBound → PreperiodicConfigurationRadicalBound → LargeCrossRatioSumForMinimal →
        ForGenericSequence → BoundedHeightFiniteness2 →
      ∀ (F : Type) [Field F] [NumberField F], UniformBoundOverField F

def MinimalImpliesBoundedFibers : Prop := LargeCrossRatioSumForMinimal → CrossRatioHeightLowerBound

end ArithmeticCore.UniformDegreeBound2
