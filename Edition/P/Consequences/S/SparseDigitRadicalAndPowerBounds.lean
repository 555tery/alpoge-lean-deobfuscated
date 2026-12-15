/- Reading edition
Defines explicit radical, perfect power exponent, and prime divisor bounds for integers
with few nonzero base-g digits, together with their dependencies and computability
requirements.
-/

module
public import P.Consequences.S.SparseDigitAbcConjectures
public import Mathlib.Computability.Partrec

@[expose] public section

namespace ArithmeticResults

open StatementData

def SparseDigitRadicalBound (κ C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 0 < N → N.Coprime g → nonzeroDigitCount g N ≤ k →
    (N : ℝ) ≤ C g k * (abcRadical N : ℝ) ^ (κ g k)

def SparseDigitPowerExponentBound (Q : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N y q : ℕ, N.Coprime g → nonzeroDigitCount g N ≤ k → 2 ≤ y →
    N = y ^ q → q ≤ Q g k

def SparseDigitPrimeDivisorBound (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 2 ≤ N → N.Coprime g → nonzeroDigitCount g N ≤ k →
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ Real.log N ≤ L g k * p

def sparseDigitRadicalExponent (κ : ℕ → ℕ) (k : ℕ) : ℕ := ∑ n ∈ Finset.range (k + 2), κ n

def sparseDigitRadicalConst (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  g * (∑ n ∈ Finset.range (k + 2), C n) * g.factorial ^ sparseDigitRadicalExponent κ k + g

def sparseDigitPowerExponentConst (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  max (sparseDigitRadicalExponent κ k) 1 + Nat.log 2 (max (sparseDigitRadicalConst C κ g k) 1) + 1

def sparseDigitPrimeDivisorConst (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  Nat.log 2 (max (sparseDigitRadicalConst C κ g k) 1) + 1 + 2 * max (sparseDigitRadicalExponent κ k) 1

def SumBoundsImplySparseDigitRadical : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → NTermAbcBound n (κ n) (C n)) →
    SparseDigitRadicalBound (fun _ k ↦ sparseDigitRadicalExponent κ k) (sparseDigitRadicalConst C κ)

def SumBoundsImplySparseDigitPower : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → NTermAbcBound n (κ n) (C n)) →
    SparseDigitPowerExponentBound (sparseDigitPowerExponentConst C κ)

def SumBoundsImplySparseDigitPrime : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → NTermAbcBound n (κ n) (C n)) →
    SparseDigitPrimeDivisorBound (sparseDigitPrimeDivisorConst C κ)

def SparseDigitConstantsComputable : Prop :=
  ∀ κ C : ℕ → ℕ, Computable κ → Computable C →
    Computable₂ (sparseDigitRadicalConst C κ) ∧ Computable₂ (sparseDigitPowerExponentConst C κ) ∧
      Computable₂ (sparseDigitPrimeDivisorConst C κ)

def SparseDigitRadicalOfSumAndAuxiliary : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → NTermAbcBound n (κ n) (C n)) → SparseDigitExpansion →
    SparseDigitRadicalBound (fun _ k ↦ sparseDigitRadicalExponent κ k) (sparseDigitRadicalConst C κ)

def SparseDigitPowerOfRadical : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, SparseDigitRadicalBound κ C →
    SparseDigitPowerExponentBound (fun g k ↦ max (κ g k) 1 + Nat.log 2 (max (C g k) 1) + 1)

def SparseDigitPrimeOfRadical : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, SparseDigitRadicalBound κ C →
    SparseDigitPrimeDivisorBound (fun g k ↦ Nat.log 2 (max (C g k) 1) + 1 + 2 * max (κ g k) 1)

end ArithmeticResults
