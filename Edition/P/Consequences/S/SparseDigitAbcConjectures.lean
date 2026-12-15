/- Reading edition
Defines sparse digit counts and formulates implications from n-term abc to radical bounds,
bounded perfect power exponents and large prime factors for numbers coprime to the base.
-/

module
public import P.Consequences.N.NTermAbcApplications

@[expose] public section

namespace ArithmeticResults

open StatementData

def nonzeroDigitCount (g N : ℕ) : ℕ := ((Nat.digits g N).filter (· ≠ 0)).length

def SparseDigitRadicalBound2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ κ C : ℝ, ∀ N : ℕ, 0 < N → N.Coprime g →
    nonzeroDigitCount g N ≤ k → (N : ℝ) ≤ C * (abcRadical N : ℝ) ^ κ

def SparseDigitRadicalBoundOfNTermAbc : Prop := NTermAbcConjecture → SparseDigitRadicalBound2

def SparseDigitExponentBound : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ Q : ℕ, ∀ N y q : ℕ, N.Coprime g → nonzeroDigitCount g N ≤ k →
    2 ≤ y → N = y ^ q → q ≤ Q

def SparseDigitExponentBoundOfNTermAbc : Prop := NTermAbcConjecture → SparseDigitExponentBound

def SparseDigitLargePrimeFactor : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → N.Coprime g →
    nonzeroDigitCount g N ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ c * Real.log N ≤ p

def SparseDigitLargePrimeFactorOfNTermAbc : Prop := NTermAbcConjecture → SparseDigitLargePrimeFactor

def SparseDigitExpansion : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ N : ℕ, ∃ (E : Finset ℕ) (d : ℕ → ℕ), E.card = nonzeroDigitCount g N ∧
    (∀ i ∈ E, 0 < d i ∧ d i < g) ∧ N = ∑ i ∈ E, d i * g ^ i

def SparseRadicalOfNTermAbcAndExpansion : Prop := NTermAbcConjecture → SparseDigitExpansion → SparseDigitRadicalBound2

def SparseExponentBoundOfRadicalBound : Prop := SparseDigitRadicalBound2 → SparseDigitExponentBound

def SparseLargePrimeOfRadicalBound : Prop := SparseDigitRadicalBound2 → SparseDigitLargePrimeFactor

end ArithmeticResults
