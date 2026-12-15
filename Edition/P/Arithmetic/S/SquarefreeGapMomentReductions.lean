/- Reading edition
Defines the next squarefree gap and formulates reductions from prime square divisibility
counts, gap tail bounds and fixed gap densities to convergence of positive moments.
-/

module
public import P.Arithmetic.C.ConsecutivePowerfulPartProductBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults Filter Topology

def SquarefreeGapMomentConvergence : Prop := ∀ A : ℝ, 0 < A → ∃ L : ℝ, Tendsto (squarefreeGapMoment A) atTop (𝓝 L)

noncomputable def nextSquarefreeGap (m : ℕ) : ℕ := sInf {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}

def NextSquarefreeGapCharacterization : Prop :=
  ∀ m g : ℕ, 1 ≤ g →
    (nextSquarefreeGap m = g ↔ Squarefree (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ Squarefree (m + i))

def SquarefreeGapMomentReindexing : Prop :=
  ∀ (A : ℝ) (N : ℕ),
    squarefreeGapMoment A N = (∑ m ∈ Finset.Icc 1 N with Squarefree m, (nextSquarefreeGap m : ℝ) ^ A) / N

def LargePrimeSquareCoverage : Prop :=
  ∀ y t : ℕ, 1 ≤ t → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (y + i)) →
    (t : ℝ) ≤ 7 * ({i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ y + i}.ncard : ℝ)

def SquarefreeDivisorRadicalBound : Prop :=
  ∀ M q : ℕ, 0 < M → Squarefree q → q ^ 2 ∣ M → q * abcRadical M ≤ M

def SquarefreeGapLengthBound : Prop :=
  ∀ m t : ℕ, 1 ≤ m → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) → t < m

def DenseSubintervalSelection : Prop :=
  ∀ (J t : ℕ) (S : Finset ℕ), 1 ≤ J → J ^ 2 ≤ t → (∀ i ∈ S, 1 ≤ i ∧ i ≤ t) → (t : ℝ) ≤ 7 * S.card →
    ∃ b : ℕ, b + J ≤ t ∧ (J : ℝ) / 7 - 1 ≤ ((S.filter (fun i => b < i ∧ i ≤ b + J)).card : ℝ)

def SmallProductSubsetSelection : Prop :=
  ∀ (s : Finset ℕ) (k : ℕ), 4 * k ≤ s.card → (∀ p ∈ s, 1 ≤ p) →
    ∃ u ⊆ s, u.card = k ∧ (∏ p ∈ u, p) ^ 4 ≤ ∏ p ∈ s, p

def LargePrimeSquarePattern : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ x₀ t₀ : ℕ, ∀ x t m : ℕ, x₀ ≤ x → t₀ ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def PrimeSquarePatternReduction : Prop :=
  LargePrimeSquareCoverage → SquarefreeDivisorRadicalBound → ConsecutiveProductRadicalLowerBound → DenseSubintervalSelection →
    SmallProductSubsetSelection → LargePrimeSquarePattern

def PrimeSquareCongruenceCount : Prop :=
  ∀ (k : ℕ) (p a : Fin k → ℕ) (x L : ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ({n : ℕ | x ≤ n ∧ n ≤ x + L ∧ ∀ i, p i ^ 2 ∣ n + a i}.ncard : ℝ) ≤
      (L + 1) / ((∏ i, p i ^ 2 : ℕ) : ℝ) + 1

def ReciprocalSquareTailBound : Prop :=
  ∀ y : ℝ, 1 ≤ y → ∀ T : Finset ℕ, (∀ m ∈ T, y < m) → ∑ m ∈ T, 1 / (m : ℝ) ^ 2 ≤ 2 / y

def DyadicSquarefreeGapTailBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, ∀ x t : ℕ, x₀ ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * x / (t : ℝ) ^ k

def DyadicGapTailReduction : Prop :=
  LargePrimeSquarePattern → SquarefreeGapLengthBound → PrimeSquareCongruenceCount → ReciprocalSquareTailBound →
      DyadicSquarefreeGapTailBound

def GlobalSquarefreeGapTailBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | x₀ ≤ m ∧ m ≤ N ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * N / (t : ℝ) ^ k

def DyadicToGlobalGapTail : Prop := DyadicSquarefreeGapTailBound → GlobalSquarefreeGapTailBound

def PeriodicPredicateDensity : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) →
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop
      (𝓝 (({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q))

def DensityByApproximation : Prop :=
  ∀ P : ℕ → Prop, (∀ η : ℝ, 0 < η → ∃ (Q : ℕ → Prop) (δ : ℝ),
      Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard : ℝ) / N) atTop (𝓝 δ) ∧
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ (P m ↔ Q m)}.ncard : ℝ) ≤ η * N) →
    ∃ L : ℝ, Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop (𝓝 L)

def LargePrimeSquareShiftCount : Prop :=
  ∀ z g N : ℕ, 1 ≤ z →
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) ≤
      (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def FixedSquarefreeGapDensity : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ δ : ℝ,
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ) / N) atTop (𝓝 δ)

def FixedGapDensityReduction : Prop :=
  NextSquarefreeGapCharacterization → PeriodicPredicateDensity → DensityByApproximation → LargePrimeSquareShiftCount →
      FixedSquarefreeGapDensity

def GapMomentConvergenceReduction : Prop :=
  SquarefreeGapMomentReindexing → NextSquarefreeGapCharacterization → GlobalSquarefreeGapTailBound →
      FixedSquarefreeGapDensity → SquarefreeGapMomentConvergence

end ArithmeticCore.ExplicitTowerInstances
