/- Reading edition
Defines discriminant and coefficient inequalities for integral cubic points outside
weighted homogeneous exceptional loci, together with explicit weight bounds and
multiplicative constants.
-/

module
public import P.Arithmetic.E.ExceptionalCubicBoundReductions
public import P.Arithmetic.E.ExplicitArithmeticHeightInequalities

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6.ExplicitInequalities2

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height

def ExceptionalCubicDiscriminantBound2 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def ExceptionalCubicCoefficientBound (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def rootHeightPrecision (m : ℕ) : ℕ := 151200 * m + 302399

def quarticDescentWeightBound (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, 24 * E d (rootHeightPrecision m)

def quarticDescentConstant (C : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  3 ^ (2 * (10 + ∑ d ∈ Finset.range 25, (C d (rootHeightPrecision m) + d ^ 3 + d ^ 2)))

def cubicDiscriminantWeightBound (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := quarticDescentWeightBound (fun d n => 4 * E 5 d n) m

def cubicDiscriminantConstant (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := quarticDescentConstant (C 5) m

def cubicCoefficientWeightBound (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := cubicDiscriminantWeightBound E (2 * m + 1)

def cubicCoefficientConstant (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 923521 * cubicDiscriminantConstant C (2 * m + 1) ^ 2

end ArithmeticCore.Heights6.ExplicitInequalities2
