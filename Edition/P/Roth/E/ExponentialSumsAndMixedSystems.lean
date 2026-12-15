/- Reading edition
Defines multivariate exponential sums, finite unions of subgroup cosets, minimal vanishing
subsums, mixed exponential and linear systems, explicit bounds, and ordered matrix
products.
-/

module
public import P.Roth.U.UniformDiophantineBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

section DerivationLemmas

variable {K : Type} [Field K] {k r : ℕ}

def unitMonomial2 (γ : Fin k → Kˣ) (n : Fin k → ℤ) : Kˣ := ∏ i, γ i ^ n i

def exponentialSum (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (n : Fin k → ℤ) : K :=
  ∑ j, a j * (unitMonomial2 (β j) n : K)

def normalizedCharacterRatios (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r)) (j₀ : Fin r) (n : Fin k → ℤ) :
    Fin r → K :=
  fun j => if j ∈ I then ((unitMonomial2 (β j) n / unitMonomial2 (β j₀) n : Kˣ) : K) else 1

def IsExponentialSum (f : (Fin k → ℤ) → K) : Prop :=
  ∃ (r : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ), ∀ n, f n = exponentialSum a β n

end DerivationLemmas

def IsFiniteUnionOfCosets {k : ℕ} (E : Set (Fin k → ℤ)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin k → ℤ) (H : Fin m → AddSubgroup (Fin k → ℤ)),
    E = {x | ∃ l, x - c l ∈ H l}

def IsMinimalVanishingSubsum {ι R : Type} [AddCommMonoid R] (y : ι → R) (I : Finset ι) : Prop :=
  2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧ ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def SatisfiesMixedSystem {s L D : ℕ} (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ) (n : Fin s → ℕ) (z : Fin D → ℤ) : Prop :=
  ∀ r, ∑ i, C r i * (q i : ℤ) ^ n i + ∑ d, C' r d * z d = b r

def minorDeterminantBound (L H : ℕ) : ℕ := L.factorial * (H + 1) ^ L

def eliminatedCoefficientBound (L H : ℕ) : ℕ := (L + 1) * minorDeterminantBound L H * (H + 1)

def cumulativeExponentBound (A : ℕ → ℕ) (s : ℕ) : ℕ := ∑ m ∈ Finset.range (s + 1), A m

def exponentialSystemBound (A : ℕ → ℕ) (s G P : ℕ) : ℕ :=
  (2 * G ^ (s + 1) * P ^ (s + 1)) ^ cumulativeExponentBound A s * G

def eliminationHeightBound (A : ℕ → ℕ) (s L H : ℕ) : ℕ :=
  minorDeterminantBound L H + (minorDeterminantBound L H).factorial + (s + 2) * exponentialSystemBound A s
      (eliminatedCoefficientBound L H) (H + 1)

def linearResidualBound (A : ℕ → ℕ) (s L H : ℕ) : ℕ := (H + 1) + s * (H + 1) * (H + 1) ^ eliminationHeightBound A s L H

def mixedSystemSolutionBound (A : ℕ → ℕ) (s L D H : ℕ) : ℕ :=
  eliminationHeightBound A s L H + minorDeterminantBound L H +
    L * minorDeterminantBound L H * (linearResidualBound A s L H + D * (H + 1) * minorDeterminantBound L H)

section IntegratedDimension

variable {K : Type} [Field K] {N k : ℕ}

def IsDiagonalizableOverField (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∃ (P : (Matrix (Fin N) (Fin N) K)ˣ) (μ : Fin N → K),
    A = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal μ *
      ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)

def interleavedMatrixPowerProduct (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (n : Fin k → ℤ) : Matrix (Fin N) (Fin N) K :=
  B 0 * (List.ofFn fun i : Fin k =>
    ((A i ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) * B i.succ).prod

end IntegratedDimension

end ArithmeticCore.Roth2.Subspace2
