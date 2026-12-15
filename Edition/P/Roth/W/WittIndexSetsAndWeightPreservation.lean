/- Reading edition
Defines fixed-weight and restricted Witt multi-index sets, an injective substitution
condition preserving weights and ideal membership, and a binomial tail criterion for
comparing their sizes.
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def firstSlotWeight : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def exactWeightIndices (p n : ℕ) (e : ℝ) : Set (WittMultiIndex (binaryDepth n)) := {a | indexWeight p 1 a = e}

def restrictedWeightIndices (p n : ℕ) (e ν : ℝ) : Set (WittMultiIndex (binaryDepth n)) := {a | indexWeight p 1 a = e ∧
    indexWeight p firstSlotWeight a < ν}

def weightPreservingLinearFormEmbedding : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p)), (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure
        p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n), Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)),
          Q ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ →
        σ Q ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ) ∧
      ∀ (t : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)),
        Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittVariables p (binaryDepth n)
            (PrimeCoordinates.PrimeFieldClosure p) 0) t →
        σ Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n α β) t

def binomialWittCountComparison : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (restrictedWeightIndices p n e ν).ncard < (exactWeightIndices p n e).ncard

end ArithmeticCore.Roth2
