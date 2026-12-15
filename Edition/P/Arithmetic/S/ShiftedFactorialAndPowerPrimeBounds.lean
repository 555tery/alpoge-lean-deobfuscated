/- Reading edition
Formulates eventual lower bounds for the largest prime factors of shifted factorials and
powers and specifies sufficient radical and logarithmic estimates.
-/

module
public import P.Arithmetic.S.SquarefreeGapAndPrimePowerFunctions
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

def ShiftedFactorialLargestPrimeBound : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n * Real.log n ≤ largestPrimeFactor ((Nat.factorial n : ℤ) + b).natAbs

def ShiftedPowerLargestPrimeBound : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n ≤ largestPrimeFactor ((a : ℤ) ^ n + b).natAbs

def RadicalFourPowLargestPrimeBound : Prop := ∀ m : ℕ, abcRadical m ≤ 4 ^ largestPrimeFactor m

def LogFactorialLowerBound : Prop :=
  ∀ n : ℕ, (n : ℝ) * Real.log n - n ≤ Real.log (Nat.factorial n)

def EstimatesToFactorialPrimeBound : Prop :=
  RadicalFourPowLargestPrimeBound → LogFactorialLowerBound → (∃ K, ShiftedFactorialRadicalInequalityAt 1 K) →
    ShiftedFactorialLargestPrimeBound

def RadicalToShiftedPowerPrimeBound : Prop := RadicalFourPowLargestPrimeBound → ShiftedPowerRadicalLowerBound →
    ShiftedPowerLargestPrimeBound

end ArithmeticCore.ExplicitTowerInstances
