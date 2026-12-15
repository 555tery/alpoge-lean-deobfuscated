/- Reading edition
Defines rational height and radical estimates, prime ideal norm conditions, and
implications transferring height conductor bounds to a natural number inequality.
-/

import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure

namespace ArithmeticCore.E.AdmissibleBounds
open NumberField IsDedekindDomain

def RationalHeightFormula : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → StatementData.ht ((a : ℚ) / c) = Real.log c

def PrimeNormValuationCriterion : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)

def PrimeNormInjective : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal

def RationalRadicalBound : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    StatementData.logarithmicRadical2 ((a : ℚ) / c) ≤ Real.log (StatementData.abcRadical (a * b * c))

def RadicalBoundOfPrimeNormLaws : Prop := PrimeNormValuationCriterion → PrimeNormInjective → RationalRadicalBound

def HeightConductorBoundMono : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → StatementData.FieldInequalityAt d ε A →
    StatementData.FieldInequalityAt d ε A'

def NaturalInequalityOfHeightAndRadical : Prop :=
  RationalHeightFormula → RationalRadicalBound → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → StatementData.FieldInequalityAt 1 ε A →
      StatementData.AbcInequalityAt ε ((3 ^ A : ℕ) : ℝ)

end ArithmeticCore.E.AdmissibleBounds
