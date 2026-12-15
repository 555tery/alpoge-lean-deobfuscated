/- Reading edition
Defines the extended variable index with pivot and slot coordinates, numeric scale
constants, weighted degrees, homogenized relation polynomials, and proves cardinality and
ceiling bounds for these parameters.
-/

import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison

section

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
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (weightDenominator k : ℝ)), weightedDegree2 (ackermannBound2 n k τ) (u j f) * baseWeight3 n k,
      (1 / 4 + smallSlack k) / weightDenominator k, (1 / (stageCount n k : ℝ) + 2 * smallSlack k) / weightDenominator k] : Fin 4 → ℝ) a
def levelWeight3 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / weightDenominator k
def stageChoice2 (s : ℕ) (j : ℕ) (f : φ) : ExtendedIndex2 ι φ s := if h : j < s then hQBound8 ⟨j, h⟩ f 0 else pairGradingTwist

def hQIndep (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((stageCount n k : ℝ) * Real.log q)⌉₊
def relationPolys (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    RelationIndex κ φ s → MvPolynomial (ExtendedIndex2 ι φ s) ℤ
  | Sum.inl i => hom (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (u j f)) (u j f) - X (hQBound8 j f 0) * X
                             (hQBound8 j f 1),
      X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1] : Fin 2 → MvPolynomial (ExtendedIndex2 ι φ s) ℤ) a
end

end ArithmeticCore.E.PositivelyHomogeneous

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial

def CardinalityBounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (ExtendedIndex2 ι φ s) ≤ hSecondCoord k ∧ Fintype.card (RelationIndex κ φ s) ≤ hSecondCoord k ∧ Fintype.card φ ≤ hSecondCoord k ∧ n ≤
      hSecondCoord k ∧ s ≤ hSecondCoord k ∧
    k < hSecondCoord k ∧ 1 ≤ k

end ArithmeticCore.E.PositivelyHomogeneous

end

end

namespace ArithmeticCore.E.PositivelyHomogeneous

theorem cardinality_bounds : CardinalityBounds := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have hKSqLeKEighth : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have hCardMulLe : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [hSecondCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end ArithmeticCore.E.PositivelyHomogeneous

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial

namespace ExtendedSetup

theorem scaleConst_cast (n k : ℕ) : (stageCount n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [stageCount]

theorem hLamSqBound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : ackermannBound2 n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold ackermannBound2
  rw [Nat.ceil_le, scaleConst_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

end ExtendedSetup

end ArithmeticCore.E.PositivelyHomogeneous

end

end
