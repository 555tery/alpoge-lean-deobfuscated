/- Reading edition
Defines an enlarged polynomial system with a homogenizing variable, four auxiliary
coordinates per stage and index, weighted relations, and scaled integer representatives.
-/

import P.Arithmetic.V.VanishingThresholdsAndAbcReductions

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial

abbrev ExtendedIndex2 (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev RelationIndex (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def pairGradingTwist : ExtendedIndex2 ι φ s := Sum.inr (Sum.inl ())
def hQBound8 (j : Fin s) (f : φ) (a : Fin 4) : ExtendedIndex2 ι φ s := Sum.inr (Sum.inr ((j, f), a))

def stageCount (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def smallSlack (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def hSecondCoord (k : ℕ) : ℕ := 1000 * k ^ 8
def weightDenominator (k : ℕ) : ℕ := 4 * k
def ackermannBound2 (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(stageCount n k : ℝ) * τ l⌉₊
def weightedDegree2 (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (ExtendedIndex2 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (pairGradingTwist : ExtendedIndex2 ι φ s)
      (E - Finsupp.weight w a))
    (U.coeff a)
def baseWeight3 (n k : ℕ) : ℝ := (1 / (stageCount n k : ℝ) + smallSlack k) / weightDenominator k
def variableWeights (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : ExtendedIndex2 ι φ s → ℝ
  | Sum.inl l => ackermannBound2 n k τ l * baseWeight3 n k
  | Sum.inr (Sum.inl _) => baseWeight3 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (weightDenominator k : ℝ)), weightedDegree2 (ackermannBound2 n k τ)
      (u j f) * baseWeight3 n k,
      (1 / 4 + smallSlack k) / weightDenominator k, (1 / (stageCount n k : ℝ) + 2 * smallSlack k) / weightDenominator k] : Fin 4 → ℝ) a
def levelWeight3 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / weightDenominator k
def stageChoice (s : ℕ) (j : ℕ) (f : φ) : ExtendedIndex2 ι φ s := if h : j < s then hQBound8 ⟨j, h⟩ f 0 else pairGradingTwist
def M' [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ := M * ∏ j : Fin s, ∏ f, eval z (u j f)

def hQIndep (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((stageCount n k : ℝ) * Real.log q)⌉₊
def evalNatLog2 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ := Nat.log q (eval z (u j f)).toNat
def y' (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : ExtendedIndex2 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ evalNatLog2 q z u j f,
      ((q : ℤ) ^ hQIndep n k q J * (q : ℤ) ^ (evalNatLog2 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ hQIndep n k q J * (q : ℤ) ^ (evalNatLog2 q z u j f + 1) -
        ((q : ℤ) ^ hQIndep n k q J * (q : ℤ) ^ (evalNatLog2 q z u j f + 1)) % eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a
def e' (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : ExtendedIndex2 ι φ s → ℕ
  | Sum.inl l => hQIndep n k q J * ackermannBound2 n k τ l
  | Sum.inr (Sum.inl _) => hQIndep n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![evalNatLog2 q z u j f, hQIndep n k q J * weightedDegree2 (ackermannBound2 n k τ)
      (u j f), evalNatLog2 q z u j f + 1,
      hQIndep n k q J + 1] : Fin 4 → ℕ) a
def relationPolys (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    RelationIndex κ φ s → MvPolynomial (ExtendedIndex2 ι φ s) ℤ
  | Sum.inl i => hom (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (u j f))
      (u j f) - X (hQBound8 j f 0) * X (hQBound8 j f 1),
      X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1] : Fin 2 →
          MvPolynomial (ExtendedIndex2 ι φ s) ℤ) a
end

end ArithmeticCore.E.PositivelyHomogeneous
