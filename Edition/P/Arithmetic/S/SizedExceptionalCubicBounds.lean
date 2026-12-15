/- Reading edition
Defines exceptional cubic inequalities with additional polynomial size constraints and
explicit size bounds for cycle reduction, quartic descent and coefficient estimates.
-/

module
public import P.Arithmetic.E.ExplicitCubicBoundAssembly
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6.ExplicitInequalities2.Sized2

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height MvPolynomial

def coeffAbsSum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def ExceptionalCubicDiscriminantBound3 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ ArithmeticCore.V.Vojta.Bounded2 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def ExceptionalCubicCoefficientBound3 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ ArithmeticCore.V.Vojta.Bounded2 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def cycleReductionSizeBound (g : ℕ) : ℕ := g * (g + 3)

def quarticDescentSizeBound (g : ℕ) : ℕ := 108 * g + 3

def combinedDescentSizeBound (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, quarticDescentSizeBound (E d (rootHeightPrecision m))

def cubicDiscriminantSizeBound (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  combinedDescentSizeBound (fun d n => cycleReductionSizeBound (E 5 d n)) m

def cubicCoefficientSizeBound (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := cubicDiscriminantSizeBound E (2 * m + 1)

end ArithmeticCore.Heights6.ExplicitInequalities2.Sized2
