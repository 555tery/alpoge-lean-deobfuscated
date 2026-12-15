/- Reading edition
Defines local densities, Euler products, counts of power-free polynomial values and large
prime square divisibility estimates in integer boxes and short intervals.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

def IsPowerFree (k : ℕ) (m : ℤ) : Prop := m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ m

section DimensionSection

variable {n : ℕ}

def residueBoxRootCount (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1) | (q : ℤ) ∣ MvPolynomial.eval x F}

def localPowerFreeDensity2 (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (residueBoxRootCount F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n)

def partialLocalDensityProduct (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, localPowerFreeDensity2 F k p

def powerFreeBoxDensity (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, partialLocalDensityProduct F k z

open scoped Classical in
def powerFreeBoxCount (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | IsPowerFree k (MvPolynomial.eval x F)}

open scoped Classical in
def largePrimeSquareBoxCount (F : MvPolynomial (Fin n) ℤ) (z : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F}

def IsAdmissibleBox2 (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i : ℤ) : ℝ)

def PowerFreeBoxAsymptotic (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ, IsAdmissibleBox2 X η a b →
    |(powerFreeBoxCount F k a b : ℝ) - powerFreeBoxDensity F k * #(Icc a b)| ≤ δ * #(Icc a b)

def PrimeSquareBoxTailBound (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ,
    IsAdmissibleBox2 X η a b → (largePrimeSquareBoxCount F z a b : ℝ) ≤ δ * #(Icc a b)

end DimensionSection

def toUnivariateMvPolynomial (f : ℤ[X]) : MvPolynomial (Fin 1) ℤ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f

def residueRootCount (f : ℤ[X]) (q : ℕ) : ℕ :=
  #{m ∈ range q | (q : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}

def powerFreeDensity2 (f : ℤ[X]) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k)

open scoped Classical in
def powerFreeIntervalCount (f : ℤ[X]) (k N H : ℕ) : ℕ :=
  #{m ∈ Ioc (N : ℤ) (N + H) | IsPowerFree k (f.eval m)}

def PowerFreeShortIntervalAsymptotic (f : ℤ[X]) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(powerFreeIntervalCount f k N H : ℝ) - powerFreeDensity2 f k * H| ≤ δ * H

open scoped Classical in
def PrimeSquareIntervalTailBound (f : ℤ[X]) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ (a : ℤ) (H : ℕ),
    -X ≤ (a : ℝ) → (a : ℝ) + H ≤ X → X ^ η ≤ H →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ δ * H

end ArithmeticResults.PolynomialSieveBounds
