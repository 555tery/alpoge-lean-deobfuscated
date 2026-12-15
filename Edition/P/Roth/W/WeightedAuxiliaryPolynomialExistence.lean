/- Reading edition
Defines real weight vectors, the Witt lift of an integral form, and a statement asserting
a nonzero integer D of controlled log height and weight-bounded auxiliary polynomials at
good primes.
-/

module
public import P.Arithmetic.E.ExposureRuleSystemsAndValuations
public import P.Roth.W.WeightedThueStatementsMirrorCopy

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

abbrev binaryDepthTwo : Fin 2 → ℕ := fun _ => 2

def realWeights (a b : ℕ) : Fin 2 → ℝ := ![(a : ℝ), (b : ℝ)]

def wittLiftOfForm (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) : WittVector p (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) binaryDepthTwo) :=
  aeval (wittVariables p binaryDepthTwo (PrimeCoordinates.PrimeFieldClosure p)) Φ

def WeightedAuxiliaryPolyExists : Prop :=
  ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), Data2 a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ 8 * δ * (Real.log (max 1 (binaryCoeffNorm Φ)) + δ) ∧
  ∀ ν : ℕ, 1 ≤ ν → ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → (δ + ν + 2) ^ 5 < p →
  ∀ x : Fin 2 → ℤ, ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) binaryDepthTwo) (e : ℝ),
    e ≤ Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1 ∧
    Q ∈ weightAtMost p binaryDepthTwo (PrimeCoordinates.PrimeFieldClosure p) (realWeights a b) e ∧
    ev (PrimeCoordinates.PrimeFieldClosure p) binaryDepthTwo (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) x) Q ≠ 0 ∧
    ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) binaryDepthTwo), K ≤ (δ + ν + 2) ^ 3 ∧
      (∀ j, A j ∈ weightAtMost p binaryDepthTwo (PrimeCoordinates.PrimeFieldClosure p) (realWeights a b) (e +
          realWeights a b i * K - δ * ν)) ∧
      wittFrobeniusSubstitution p binaryDepthTwo (PrimeCoordinates.PrimeFieldClosure p) (X i) ^ K * Q = ∑ j ∈ Finset.range (ν + 1),
        (wittLiftOfForm p Φ).coeff 0 ^ (p * (ν - j)) * (wittLiftOfForm p Φ).coeff 1 ^ j * A j

end ArithmeticCore.Roth2
