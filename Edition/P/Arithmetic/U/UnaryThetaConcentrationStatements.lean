/- Reading edition
Defines shifted Gaussian sums and states L¹ and L² comparisons, a twisted Gaussian bound
and an ambiguity-function dichotomy for unary theta components, packaging them into
concentration bounds.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Real UpperHalfPlane ArithmeticResults
open scoped Classical

noncomputable def shiftedGaussianSum (c : ZMod 48) (β : ℝ) : ℝ :=
  ∑' k : ℤ, exp (-β * ((c.val : ℝ) + 48 * k) ^ 2)

def UnaryThetaL1Bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ),
    ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ≤ shiftedGaussianSum c (2 * π * τ.im / (48 * p))

def UnaryThetaL2LowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    shiftedGaussianSum c (4 * π * τ.im / (48 * p)) ≤ 2 * ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2

def GaussianSumSquareBound : Prop :=
  ∀ (c : ZMod 48) (β : ℝ), 0 < β →
    shiftedGaussianSum c β ^ 2 ≤ 4 * (1 + 1 / √β) * shiftedGaussianSum c (2 * β)

def UnaryThetaL1L2Comparison : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖unaryThetaComponent c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2

def L1L2ComparisonAssembly : Prop := UnaryThetaL1Bound → UnaryThetaL2LowerBound → GaussianSumSquareBound → UnaryThetaL1L2Comparison

def UnaryThetaCorrelationFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p), 5 ≤ p →
    ambiguityFunction (unaryThetaComponent c τ) a b = ∑' d : ℤ, ∑' j : ℤ,
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0

def TwistedGaussianSumBound : Prop :=
  ∀ (β θ : ℝ) (u₀ : ℤ) (M : ℕ), 0 < β → 1 ≤ M →
    ‖∑' j : ℤ, (exp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ)‖ ≤
      (1 + 2 * √(π / β) / M) * exp (-(π ^ 2 * (M * θ - round (M * θ)) ^ 2 / (β * M ^ 2)))

def AmbiguityDichotomy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), (2 : ℝ) ^ 200 ≤ p → τ ∈ ModularGroup.fd →
    τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖ambiguityFunction (unaryThetaComponent c τ) a b‖ ≤ (∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im)

def AmbiguityDichotomyAssembly : Prop := UnaryThetaCorrelationFormula → TwistedGaussianSumBound →
    UnaryThetaL2LowerBound → AmbiguityDichotomy

def ConcentrationAssembly : Prop := UnaryThetaL1L2Comparison → AmbiguityDichotomy → ArithmeticResults.UnaryThetaConcentrationBounds

end ArithmeticCore.ExtendedVars.RationalPlaces
