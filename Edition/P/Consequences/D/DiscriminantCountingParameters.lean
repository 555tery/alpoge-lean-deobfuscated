/- Reading edition
Defines arithmetic invariants of integer coefficient pairs, signed discriminant regions
and their volumes, coprime pair counting hypotheses, and explicit constants for counting
estimates.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData MeasureTheory

def discriminantForm (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

def IsMinimalPair (A B : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def conductorAwayFromTwoThree (A B : ℤ) : ℕ :=
  ∏ p ∈ (discriminantForm A B).natAbs.primeFactors with 5 ≤ p, if (p : ℤ) ∣ A then p ^ 2 else p

def coefficientHeight (A B : ℤ) : ℕ := max (A.natAbs ^ 3) (B.natAbs ^ 2)

def discriminantTermGcd (A B : ℤ) : ℕ := Nat.gcd (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)

def reducedCubicTerm (A B : ℤ) : ℤ := 4 * A ^ 3 / (discriminantTermGcd A B : ℤ)

def reducedSquareTerm (A B : ℤ) : ℤ := 27 * B ^ 2 / (discriminantTermGcd A B : ℤ)

def reducedDiscriminant (A B : ℤ) : ℤ := reducedCubicTerm A B + reducedSquareTerm A B

def normalizedAbcPair (A B : ℤ) : ℕ × ℕ :=
  if 0 < reducedCubicTerm A B then ((reducedCubicTerm A B).natAbs, (reducedSquareTerm A B).natAbs)
  else if 0 < reducedDiscriminant A B then ((reducedDiscriminant A B).natAbs, (reducedCubicTerm A B).natAbs)
  else ((reducedSquareTerm A B).natAbs, (reducedDiscriminant A B).natAbs)

def omittedCommonPrimeProduct (A B : ℤ) : ℕ :=
  ∏ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors with
    (5 : ℕ) ≤ p ∧ ¬ ((p : ℕ) : ℤ) ∣ reducedCubicTerm A B * reducedSquareTerm A B * reducedDiscriminant A B, p

def jInvariant2 (A B : ℤ) : ℚ := ((6912 * A ^ 3 : ℤ) : ℚ) / (discriminantForm A B : ℚ)

def jInvariantHeight (A B : ℤ) : ℕ := max (jInvariant2 A B).num.natAbs (jInvariant2 A B).den

def IsLargeHeightConductorPair (X Z : ℝ) (A B : ℤ) : Prop :=
  IsMinimalPair A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ discriminantForm A B ≠ 0 ∧
    (conductorAwayFromTwoThree A B : ℝ) ≤ X ∧ Z ≤ (coefficientHeight A B : ℝ)

def signedDiscriminantRegion (σ : ℤ) (X : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ∧ (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ≤ X}

def truncatedDiscriminantRegion (σ : ℤ) (X Z : ℝ) : Set (ℝ × ℝ) := {p | p ∈ signedDiscriminantRegion σ X ∧ |p.1| ^ 3 ≤ Z}

noncomputable def unitDiscriminantVolume (σ : ℤ) : ℝ := (volume (signedDiscriminantRegion σ 1)).toReal

noncomputable def verticalSliceLength (σ : ℤ) (X a : ℝ) : ℝ :=
  (volume {b : ℝ | (a, b) ∈ signedDiscriminantRegion σ X}).toReal

noncomputable def zetaTen : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 10

def truncatedDiscriminantLattice (σ : ℤ) (X Z : ℝ) : Set (ℤ × ℤ) :=
  {q | 0 < σ * discriminantForm q.1 q.2 ∧ ((σ * discriminantForm q.1 q.2 : ℤ) : ℝ) ≤ X ∧
    ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z}

def ReciprocalNaturalInequalities (K : ℕ → ℕ) : Prop := ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)

def CoprimeRadicalCountFamily (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (abcRadical (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C n * Y * X ^ (1 / ((n : ℝ) + 1))

def CoprimeRadicalCountBound : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (abcRadical (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C * Y * X ^ η

def twoThreePowerFactor : ℕ := 2 ^ 12 * 3 ^ 14

def primeFactorPowerConstant (n : ℕ) : ℕ := 2 ^ 2 ^ (n + 1)

def abcPairSizeConstant (K : ℕ → ℕ) : ℕ := max 2 (K 34 ^ 7 * (31 * twoThreePowerFactor) ^ 8)

def fixedPrimeProductConstant (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  36 * twoThreePowerFactor * primeFactorPowerConstant (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79)) *
    abcPairSizeConstant K

def largeHeightCountConstant (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  fixedPrimeProductConstant K C n * (1 + twoThreePowerFactor * abcPairSizeConstant K + 36 * (n + 1))

def zeroCoefficientCountConstant (n : ℕ) : ℕ := 104 * primeFactorPowerConstant (3 * n + 2) ^ 3

def augmentedCountingBound (C : ℕ → ℕ) (n : ℕ) : ℕ := zeroCoefficientCountConstant n + 9 + C n

def jHeightCountConstant (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 5 * (C₁ n + C₂ n)

def discriminantErrorConstant (C : ℕ → ℕ) (n : ℕ) : ℕ := 1044 + C n

end ArithmeticResults.DiscriminantCounting
