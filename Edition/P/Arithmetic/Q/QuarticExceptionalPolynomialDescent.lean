/- Reading edition
Formulates a height bound outside a homogeneous exceptional locus, descent to a weighted
polynomial in x, y and a, and arithmetic estimates for the five-point root configuration.
-/

module
public import P.Arithmetic.Q.QuarticRootDifferenceHeightReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height

def ExceptionalRootDifferenceHeightBound : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (rootDifferenceProduct t) ≤ badPrimeConductor (rootsWithInfinity t) + ε * crossRatioHeightSum (rootsWithInfinity t) +
          log |(discr F : ℝ)| + C

def RootDifferenceHeightBoundReduction : Prop := CrossRatioHeightInequality → ExceptionalRootDifferenceHeightBound

def QuarticExceptionalPolynomialDescent : Prop :=
  ∀ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), G.IsHomogeneous e → ¬ (∑ i, MvPolynomial.X i) ∣ G →
    ∃ G' : MvPolynomial (Fin 3) ℤ, G' ≠ 0 ∧ G'.IsWeightedHomogeneous ![2, 3, 4] (24 * e) ∧
      ∀ (K : Type) [Field K] (a x y : K) (t : Fin 4 → K), QuarticRootRelations a x y t →
        MvPolynomial.aeval ![x, y, a] G' ≠ 0 → MvPolynomial.aeval t G ≠ 0

def RootConfigurationArithmeticBounds : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → QuarticRootRelations (a : F) x y t →
      Function.Injective t ∧
      badPrimeConductor (rootsWithInfinity t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      crossRatioHeightSum (rootsWithInfinity t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def CubicCrossRatioHeightBound : Prop := QuarticDifferenceIdentities → RootConfigurationArithmeticBounds

end ArithmeticCore.Heights6
