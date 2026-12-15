/- Reading edition
States explicit and arbitrary ε counting bounds for primitive coefficient pairs by
conductor, coefficient height, j-invariant height and signed discriminant under abc and
coprime radical counting hypotheses.
-/

module
public import P.Consequences.D.DiscriminantCountingParameters

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData

def LargeHeightCountFamily (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsLargeHeightConductorPair X Z q.1 q.2) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def LargeHeightCountBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsLargeHeightConductorPair X Z q.1 q.2) → (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def ExplicitLargeHeightCountReduction : Prop :=
  ∀ K C : ℕ → ℕ, ReciprocalNaturalInequalities K → CoprimeRadicalCountFamily C → LargeHeightCountFamily (largeHeightCountConstant K C)

def LargeHeightCountFromAbc : Prop := ExplicitEstimateStatements → CoprimeRadicalCountBound → LargeHeightCountBound

def ConductorCountFamily (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))

def MinimalPairRadicalCountingBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C * X ^ ((5 : ℝ) / 6 + ε)

def ExplicitConductorCountReduction : Prop :=
  ∀ K C : ℕ → ℕ, ReciprocalNaturalInequalities K → CoprimeRadicalCountFamily C → ConductorCountFamily (augmentedCountingBound (largeHeightCountConstant K C))

def ConductorCountFromAbc : Prop := ExplicitEstimateStatements → CoprimeRadicalCountBound → MinimalPairRadicalCountingBound

def LargeJHeightCountFamily (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (jInvariantHeight q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def LargeJHeightCountBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (jInvariantHeight q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def ExplicitJHeightCountReduction : Prop :=
  ∀ K C : ℕ → ℕ, ReciprocalNaturalInequalities K → CoprimeRadicalCountFamily C →
    LargeJHeightCountFamily (jHeightCountConstant (largeHeightCountConstant K C) (augmentedCountingBound (largeHeightCountConstant K C)))

def JHeightCountFromAbc : Prop := ExplicitEstimateStatements → CoprimeRadicalCountBound → LargeJHeightCountBound

def SignedDiscriminantCountFamily (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∃ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ IsMinimalPair q.1 q.2 ∧ 0 < σ * discriminantForm q.1 q.2 ∧
      ((σ * discriminantForm q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
    |(S.card : ℝ) - unitDiscriminantVolume σ / zetaTen * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def SignedDiscriminantAsymptotic : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    ∃ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ IsMinimalPair q.1 q.2 ∧ 0 < σ * discriminantForm q.1 q.2 ∧
        ((σ * discriminantForm q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
      |(S.card : ℝ) - unitDiscriminantVolume σ / zetaTen * X ^ ((5 : ℝ) / 6)| ≤ C * X ^ ((2 : ℝ) / 3 + ε)

def ExplicitDiscriminantCountReduction : Prop :=
  ∀ K C : ℕ → ℕ, ReciprocalNaturalInequalities K → CoprimeRadicalCountFamily C → SignedDiscriminantCountFamily (discriminantErrorConstant (largeHeightCountConstant K C))

def DiscriminantAsymptoticFromAbc : Prop := ExplicitEstimateStatements → CoprimeRadicalCountBound → SignedDiscriminantAsymptotic

end ArithmeticResults.DiscriminantCounting
