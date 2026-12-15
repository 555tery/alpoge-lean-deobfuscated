/- Reading edition
Defines families of natural radical inequalities and squarefree form height bounds
parameterized by reciprocal exponents of the form 1/(j + 1).
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants
public import P.Arithmetic.S.SquarefreeFormWittConstraints

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData

def naturalInequalityFamily (K : ℕ → ℕ) : Prop := ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)

def squarefreeFormHeightFamily (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ q t : ℕ, 3 ≤ q → ArithmeticCore.Gadget.squarefreeFormHeightBound 1 q (1 / ((t : ℝ) + 1)) (T q t)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
