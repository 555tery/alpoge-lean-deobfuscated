/- Reading edition
Defines weighted homogenization, two auxiliary relations per selected variable, and the
numerators and denominator exponents of the extended evaluation point.
-/

import P.NumberFields.N.NumberFieldWittVanishingReductions
import P.Arithmetic.W.WittHomogenizationTransferConditions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount
    ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice hQIndep)

section
variable {ι κ : Type} {s : ℕ}

def selectedVariableFamily (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def extendedVariableWeights (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : ExtendedIndex2 ι Unit s → ℝ :=
    variableWeights n k τ (selectedVariableFamily u)

def unitSlotIndex (s : ℕ) (j : ℕ) : ExtendedIndex2 ι Unit s := stageChoice s j ()

def weightedHomogenize2 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (ExtendedIndex2 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (pairGradingTwist : ExtendedIndex2 ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)

def extendedRelationPolys {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) :
    RelationIndex κ Unit s → MvPolynomial (ExtendedIndex2 ι Unit s) R
  | Sum.inl i => weightedHomogenize2 (ackermannBound2 n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (hQBound8 j f 0) * X (hQBound8 j f 1),
      X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1] : Fin 2 →
          MvPolynomial (ExtendedIndex2 ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def to_exp_poly (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def large_level (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def extendedNumerator (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : ExtendedIndex2 ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ to_exp_poly q (z (u j)),
      (q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def extendedDenominatorExponent (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : ExtendedIndex2 ι Unit s → ℕ
  | Sum.inl l => hQIndep n k q J * ackermannBound2 n k τ l
  | Sum.inr (Sum.inl _) => hQIndep n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![to_exp_poly q (z (u j)), hQIndep n k q J * ackermannBound2 n k τ (u j),
      to_exp_poly q (z (u j)) + 1,
      hQIndep n k q J + 1] : Fin 4 → ℕ) a

def relationWeightSup (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (ackermannBound2 n k τ) a
end Field

end ArithmeticCore.NumberFields.PositivelyHomogeneous
