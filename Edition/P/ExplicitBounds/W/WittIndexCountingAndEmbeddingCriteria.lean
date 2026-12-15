/- Reading edition
Defines exact weight indices with a strict first-slot bound and formulates a linear form
embedding property and a counting criterion using a binomial upper tail.
-/

import P.ExplicitBounds.R.RothMethodComponentStatements

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def firstSlotIndicator : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def indicesOfExactWeight (p n : ℕ) (e : ℝ) : Set (WittMultiIndex (constDepth n)) := {a | indexWeight p 1 a = e}

def exactWeightIndicesFirstSlotLt (p n : ℕ) (e ν : ℝ) : Set (WittMultiIndex (constDepth n)) :=
    {a | indexWeight p 1 a = e ∧ indexWeight p firstSlotIndicator a < ν}

def InjectiveCoordinateChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure
        p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)),
          Q ∈ exactWeight p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ →
        σ Q ∈ exactWeight p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ) ∧
      ∀ (t : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)),
        Q ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (wittVariables p (constDepth n)
            (PrimeCoordinates.PrimeFieldClosure p) 0) t →
        σ Q ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n α β) t

def WeightedIndexCardinalityBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (exactWeightIndicesFirstSlotLt p n e ν).ncard < (indicesOfExactWeight p n e).ncard

end ArithBounds.RothTheorem2
