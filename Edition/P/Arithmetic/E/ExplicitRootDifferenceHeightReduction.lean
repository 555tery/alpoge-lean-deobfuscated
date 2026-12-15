/- Reading edition
Defines an exceptional height bound for products of differences among four distinct roots
and its reduction to a five-point cycle height bound.
-/

module
public import P.Arithmetic.E.ExplicitExceptionalCubicBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6.ExplicitInequalities2

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height

def ExceptionalRootDifferenceHeightBound2 (E C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), e ≤ E d n ∧ G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (rootDifferenceProduct t) ≤ badPrimeConductor (rootsWithInfinity t) +
          1 / ((n : ℝ) + 1) * crossRatioHeightSum (rootsWithInfinity t) + log |(discr F : ℝ)| + (C d n : ℝ)

def RootDifferenceBoundFromCycles : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, ExplicitInequalities2.ExceptionalCycleHeightBound E C → ExceptionalRootDifferenceHeightBound2 (fun d n => 4 * E 5 d n) (C 5)

end ArithmeticCore.Heights6.ExplicitInequalities2
