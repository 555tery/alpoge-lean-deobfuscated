/- Reading edition
Defines explicit size bounds and the intermediate claims needed to derive bounded
algebraic dependence from monic relations, polynomial remainders and integer linear
dependence.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

def monomialDegreeBound (g : ℕ) : ℕ := (4 * (g + 1)) ^ (4 * g + 4)

def exceptionalRelationBound (g : ℕ) : ℕ := (4 * (g + 1)) ^ (8 * g + 8)

def BoundedMonicRescaling : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (x : E.K), AlgOfSize2 g E.y x →
  ∃ (a : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), Bounded2 g a ∧ aeval E.y a ≠ 0 ∧ W.Monic ∧
    W.natDegree ≤ g ∧ (∀ k, Bounded2 (g * g) (W.coeff k)) ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y a * x) = 0

def MonicRemainderBound : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, Bounded2 g (W.coeff i)) → ∀ j, Bounded2 ((g + 1) * k) ((Polynomial.X ^ k %ₘ W).coeff j)

def BoundedIntegerKernel : Prop := ∀ (α β σ : Type) [Fintype α] [Fintype β] [Fintype σ] (s : ℕ)
  (c : α → β → MvPolynomial σ ℤ), (∀ a b, Bounded2 s (c a b)) →
  2 * Fintype.card β * (s + 1) ^ Fintype.card σ < Fintype.card α →
    ∃ ξ : α → ℤ, ξ ≠ 0 ∧ (∀ a, (ξ a).natAbs ≤ Fintype.card α * 2 ^ s) ∧ ∀ b, ∑ a, ξ a • c a b = 0

def ExceptionalOfMonicRelations : Prop := MonicRemainderBound → BoundedIntegerKernel →
  ∀ (σ κ K : Type) [Fintype σ] [Fintype κ] [Field K] (g : ℕ) (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ)),
    Fintype.card σ < Fintype.card κ → Fintype.card κ ≤ g → (∀ l, Bounded2 g (a l) ∧ aeval y (a l) ≠ 0) →
    (∀ l, (W l).Monic ∧ (W l).natDegree ≤ g ∧ ∀ i, Bounded2 (g * g) ((W l).coeff i)) →
    (∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) → Exceptional2 (exceptionalRelationBound g) z

def RelationBoundBelowLift : Prop := ∀ G G', Lift G G' → ∀ g, exceptionalRelationBound g ≤ G' g

def DependenceBoundAssembly : Prop := BoundedMonicRescaling → MonicRemainderBound → BoundedIntegerKernel →
    ExceptionalOfMonicRelations → RelationBoundBelowLift → CountOfLift

end ArithmeticCore.V.Vojta.Size2
