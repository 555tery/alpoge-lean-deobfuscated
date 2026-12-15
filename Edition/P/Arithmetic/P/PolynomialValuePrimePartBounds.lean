/- Reading edition
Defines an upper bound for the part of a separable polynomial value supported on a finite
prime set and reduces it to growth and radical estimates.
-/

module
public import P.Arithmetic.S.SquarefreeGapAndPrimePowerFunctions
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults Polynomial

def PolynomialValueSPartBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      (primePartOn S (f.eval m).natAbs : ℝ) ≤ C * |(m : ℝ)| ^ (1 + ε)

def RadicalMulSPartBound : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → abcRadical k * primePartOn S k ≤ (∏ p ∈ S with p.Prime, p) * k

def PolynomialEvalGrowthBound : Prop :=
  ∀ f : ℤ[X], ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → |((f.eval m : ℤ) : ℝ)| ≤ C * |(m : ℝ)| ^ f.natDegree

def RadicalToPolynomialSPartBound : Prop := RadicalMulSPartBound → PolynomialEvalGrowthBound →
    PolynomialValueRadicalLowerBound → PolynomialValueSPartBound

end ArithmeticCore.ExplicitTowerInstances
