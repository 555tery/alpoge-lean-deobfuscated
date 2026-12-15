/- Reading edition
Defines reductions connecting exponential zero sets to finite unions of cosets and prime
power equations to bounded solutions and computable solvability.
-/

module
public import P.Roth.E.ExponentialSumsAndMixedSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def ExponentialZerosFiniteCosetUnion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    IsFiniteUnionOfCosets {n | exponentialSum a β n = 0}

def ExponentialZerosOfSubspaceBound : Prop := UnitEquationBoundExistence → ExponentialZerosFiniteCosetUnion

def PrimePowerSystemSolutionBound (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      SatisfiesMixedSystem q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        SatisfiesMixedSystem q C C' b n' z' ∧ (∀ i, n' i ≤ B s L D H) ∧ ∀ d, |z' d| ≤ B s L D H

def ExistsPrimePowerSystemBound : Prop := ∃ B : ℕ → ℕ → ℕ → ℕ → ℕ, PrimePowerSystemSolutionBound B

def PrimePowerBoundOfHeightEstimates : Prop := ZeroSumRadicalBoundExistence → ExistsPrimePowerSystemBound

def ExplicitPrimePowerBoundReduction (A : ℕ → ℕ) : Prop := ZeroSumRadicalBounds A →
    PrimePowerSystemSolutionBound (mixedSystemSolutionBound A)

def ComputablePrimePowerSolvability : Prop :=
  ∀ s L D : ℕ, ComputablePred fun x : (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) ×
      (Fin L → ℤ) =>
    (∀ i, (x.1 i).Prime) ∧ ∃ (n : Fin s → ℕ) (z : Fin D → ℤ),
      SatisfiesMixedSystem x.1 x.2.1 x.2.2.1 x.2.2.2 n z

def PrimePowerSolvabilityReduction : Prop := ComputableZeroSumRadicalBounds → ComputablePrimePowerSolvability

def MatrixProductZerosFiniteCosetUnion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N k m : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (G : Fin m → MvPolynomial (Fin N × Fin N) K),
    (∀ i, IsDiagonalizableOverField (A i : Matrix (Fin N) (Fin N) K)) →
      IsFiniteUnionOfCosets {n | ∀ l, MvPolynomial.eval (fun x => interleavedMatrixPowerProduct B A n x.1 x.2) (G l) = 0}

def MatrixProductZerosOfSubspaceBound : Prop := UnitEquationBoundExistence → MatrixProductZerosFiniteCosetUnion

def BoundedFormHeightFiniteness : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (B : ℝ), {x : Fin m → K | formHeight2 x ≤ B}.Finite

def FinitePlaceSupportOfUnitProducts : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (γ : ι → Kˣ),
    ∃ T : Finset (FinitePlace K), ∀ e : ι → ℤ, isUnitOutside T ((∏ i, γ i ^ e i : Kˣ) : K)

def NormalizedUnitSumFiniteness : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (FinitePlace K)) (r : ℕ) (a : Fin r → K)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {x : Fin r → K | x j₀ = 1 ∧ (∀ j, j ∉ I → x j = 1) ∧ (∀ j ∈ I, isUnitOutside T (x j)) ∧
        IsMinimalVanishingSubsum (fun j => a j * x j) I}.Finite

def UnitSumFinitenessOfHeightBound : Prop := UnitEquationBoundExistence → BoundedFormHeightFiniteness → NormalizedUnitSumFiniteness

def MinimalSumRatioFiniteness : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {ρ : Fin r → K | ∃ n : Fin k → ℤ,
        IsMinimalVanishingSubsum (fun j => a j * (unitMonomial2 (β j) n : K)) I ∧
          ρ = normalizedCharacterRatios β I j₀ n}.Finite

def RatioFinitenessOfUnitSums : Prop := FinitePlaceSupportOfUnitProducts → NormalizedUnitSumFiniteness → MinimalSumRatioFiniteness

def MinimalZeroSumDecomposition : Prop :=
  ∀ (R : Type) [AddCommGroup R] (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → R),
    ∑ i, y i = 0 → ∃ P : Finset (Finset ι), (∀ I ∈ P, IsMinimalVanishingSubsum y I) ∧
      (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I

def CosetEquationAndClosureLaws : Prop :=
  (∀ (G : Type) [CommGroup G] (k m : ℕ) (γ : Fin m → Fin k → G) (c : Fin m → G),
    IsFiniteUnionOfCosets {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l}) ∧
  (∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, IsFiniteUnionOfCosets (E i)) → IsFiniteUnionOfCosets (⋃ i, E i)) ∧
  ∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, IsFiniteUnionOfCosets (E i)) → IsFiniteUnionOfCosets (⋂ i, E i)

def ExponentialZerosOfFiniteRatios : Prop :=
  MinimalZeroSumDecomposition → MinimalSumRatioFiniteness → CosetEquationAndClosureLaws → ExponentialZerosFiniteCosetUnion

def BoundedRationalImageDenominator : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ M : ℤ, M ≠ 0 ∧ |M| ≤ minorDeterminantBound L H ∧
      ∀ (v : Fin L → ℤ) (V : ℕ), (∀ r, |v r| ≤ V) →
        (∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d) →
          ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = M * v r) ∧
            ∀ d, |y d| ≤ L * minorDeterminantBound L H * V

def BoundedRationalImageEquations : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ f : Fin L → Fin L → ℤ, (∀ l r, |f l r| ≤ minorDeterminantBound L H) ∧
      ∀ v : Fin L → ℤ, (∀ l, ∑ r, f l r * v r = 0) ↔
        ∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d

def IntegerImageCriterionAndBound : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ (M : ℤ) (f : Fin L → Fin L → ℤ), M ≠ 0 ∧ |M| ≤ minorDeterminantBound L H ∧
      (∀ l r, |f l r| ≤ minorDeterminantBound L H) ∧
      (∀ w : Fin L → ℤ, (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) ↔
        (∀ l, ∑ r, f l r * w r = 0) ∧ ∃ z : Fin D → ℤ, ∀ r, M ∣ w r - ∑ d, C' r d * z d) ∧
      ∀ (w : Fin L → ℤ) (W : ℕ), (∀ r, |w r| ≤ W) →
        (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) →
          ∃ z : Fin D → ℤ, (∀ r, ∑ d, C' r d * z d = w r) ∧
            ∀ d, |z d| ≤ minorDeterminantBound L H +
              L * minorDeterminantBound L H * (W + D * (H + 1) * minorDeterminantBound L H)

def IntegerImageOfRationalImageBounds : Prop := BoundedRationalImageDenominator → BoundedRationalImageEquations →
    IntegerImageCriterionAndBound

def FactorialPeriodPowerCongruence : Prop :=
  ∀ (q M : ℤ) (F : ℕ), M ≠ 0 → |M| ≤ F → ∀ n t : ℕ, F ≤ n →
    M ∣ q ^ (n + t * F.factorial) - q ^ n

def MinimalPrimePowerExponentBounds (A : ℕ → ℕ) : Prop :=
  ∀ (s G P : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ s + 1 →
    ∀ (c : ι → ℤ) (p e : ι → ℕ) (I : Finset ι), (∀ i, |c i| ≤ G) →
      (∀ i, p i = 1 ∨ (p i).Prime) → (∀ i, p i ≤ P) →
      IsMinimalVanishingSubsum (fun i => c i * (p i : ℤ) ^ e i) I →
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
          (p i ≠ p j → e i < exponentialSystemBound A s G P) ∧ (p i = p j → e i < e j + exponentialSystemBound A s G P)

def PrimeExponentBoundsOfHeightBound (A : ℕ → ℕ) : Prop := ZeroSumRadicalBounds A → MinimalPrimePowerExponentBounds A

def BlockwiseExponentReduction : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (B m₀ P : ℕ),
    0 < P →
    (∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B)) →
    ∃ e' : ι → ℕ, (∀ i, e' i ≤ e i ∧ P ∣ e i - e' i ∧ (e' i < e i → m₀ ≤ e' i ∧ p i ≠ 1)) ∧
      (∀ i, p i ≠ 1 → e' i ≤ m₀ + P + Fintype.card ι * B) ∧
      ∀ I ∈ 𝓑, ∃ δ : ℕ, ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i)

def PrimePowerSystemExponentBound (A : ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      SatisfiesMixedSystem q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        SatisfiesMixedSystem q C C' b n' z' ∧ ∀ i, n' i ≤ eliminationHeightBound A s L H

def SystemExponentBoundOfBlockReduction (A : ℕ → ℕ) : Prop :=
  IntegerImageCriterionAndBound → FactorialPeriodPowerCongruence → MinimalZeroSumDecomposition →
      MinimalPrimePowerExponentBounds A → BlockwiseExponentReduction →
    PrimePowerSystemExponentBound A

def SolutionBoundOfExponentBound (A : ℕ → ℕ) : Prop :=
  PrimePowerSystemExponentBound A → IntegerImageCriterionAndBound → PrimePowerSystemSolutionBound (mixedSystemSolutionBound A)

def SolvabilityOfComputableSolutionBound : Prop :=
  ∀ B : ℕ × ℕ × ℕ × ℕ → ℕ, Computable B →
    PrimePowerSystemSolutionBound (fun s L D H => B (s, L, D, H)) → ComputablePrimePowerSolvability

def PrimePowerBoundComputability : Prop :=
  ∀ A : ℕ → ℕ, Computable A →
    Computable fun x : ℕ × ℕ × ℕ × ℕ => mixedSystemSolutionBound A x.1 x.2.1 x.2.2.1 x.2.2.2

def ExponentialSumClosureLaws : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ),
    (∀ c : K, IsExponentialSum (fun _ : Fin k → ℤ => c)) ∧
    (∀ (i : Fin k) (μ : Kˣ), IsExponentialSum (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K))) ∧
    (∀ f g : (Fin k → ℤ) → K, IsExponentialSum f → IsExponentialSum g → IsExponentialSum (f + g)) ∧
    ∀ f g : (Fin k → ℤ) → K, IsExponentialSum f → IsExponentialSum g → IsExponentialSum (f * g)

def MatrixPolynomialExponentialExpansion : Prop :=
  ∀ (K : Type) [Field K] (N k : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ),
    (∀ i, IsDiagonalizableOverField (A i : Matrix (Fin N) (Fin N) K)) →
      ∀ G : MvPolynomial (Fin N × Fin N) K,
        IsExponentialSum fun n => MvPolynomial.eval (fun x => interleavedMatrixPowerProduct B A n x.1 x.2) G

def MatrixExpansionOfClosureLaws : Prop := ExponentialSumClosureLaws → MatrixPolynomialExponentialExpansion


def ZeroSumPartitionRatioHeightBound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    (∀ j i, isUnitOutside T (β j i : K)) → ∀ n, exponentialSum a β n = 0 →
      ∃ P : Finset (Finset (Fin r)),
        (∀ I ∈ P, IsMinimalVanishingSubsum (fun j => a j * (unitMonomial2 (β j) n : K)) I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ (∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I) ∧
        ∀ I ∈ P, ∀ j₀ ∈ I, ∀ j ∈ I,
          formHeight2 ![((unitMonomial2 (β j) n / unitMonomial2 (β j₀) n : Kˣ) : K)] ≤
            A (I.card - 1) d * (1 + ∑ j' ∈ I, formHeight2 ![a j' / a j₀] +
              Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T))

def PartitionBoundOfUnitHeightBound (A : ℕ → ℕ → ℕ) : Prop := UnitEquationHeightBounds A → ZeroSumPartitionRatioHeightBound A

def NormalizedUnitSumHeightBound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r : ℕ) (a x : Fin r → K) (I : Finset (Fin r)) (j₀ : Fin r),
    j₀ ∈ I → x j₀ = 1 → (∀ j ∈ I, isUnitOutside T (x j)) →
    IsMinimalVanishingSubsum (fun j => a j * x j) I → ∀ j ∈ I,
      formHeight2 ![x j] ≤ A (I.card - 1) d * (1 + ∑ j' ∈ I, formHeight2 ![a j' / a j₀] +
        Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T))

def NormalizedHeightBoundReduction (A : ℕ → ℕ → ℕ) : Prop := UnitEquationHeightBounds A → NormalizedUnitSumHeightBound A

def PartitionBoundOfNormalizedHeight (A : ℕ → ℕ → ℕ) : Prop :=
  MinimalZeroSumDecomposition → NormalizedUnitSumHeightBound A → ZeroSumPartitionRatioHeightBound A

end ArithmeticCore.Roth2.Subspace2
