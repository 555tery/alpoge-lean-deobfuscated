/- Reading edition
Defines the image of weight-bounded polynomials under relation evaluation, the evaluated
Witt denominator, the quotient Witt family built from relations times a negated inverse
numerator, and a truncated Taylor linear operator.
-/

module
public import P.Arithmetic.T.TruncatedTaylorOperatorSpec

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def positiveFilteredSpan {ι κ : Type} (w : ℝ) (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) : Submodule K (JetCoeffIndex K n ι) :=
  (exactWeight p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def evaluatedDenominator : WittVector p (JetCoeffIndex K n (α ⊕ β)) := evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) den

def graphSubstitution2 : CoordinateFamily p (α ⊕ β) (JetCoeffIndex K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittInverseNumerator n (evaluatedDenominator p K n den)

def taylorOperator2 [Finite α] [Finite β] (t : ℕ) : JetCoeffIndex K n (α ⊕ β) →ₗ[K] JetCoeffIndex K n (α ⊕ β) :=
  ∑ I ∈ indicesWeightBelow p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((evaluatedDenominator p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - frobeniusWeight2 p I)) *
      ev K _ (graphSubstitution2 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end ArithmeticCore.UniformSelection.IsSplitGadget
