/- Reading edition
Formulates algebraic identities for quartic root differences and reductions combining
complex lower bounds and finite place valuation estimates into a global logarithmic height
inequality.
-/

module
public import P.Arithmetic.E.ExceptionalCubicBoundsAndQuarticRoots

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height

def QuarticDifferenceIdentities : Prop :=
  ∀ (K : Type) [CommRing K] (a b x y : K) (t : Fin 4 → K), y ^ 2 = x ^ 3 + a * x + b →
    QuarticRootRelations a x y t → ∀ u v : K, u = (t 0 - t 1) * (t 2 - t 3) → v = (t 0 - t 2) * (t 3 - t 1) →
      u + v = -((t 0 - t 3) * (t 1 - t 2)) ∧ u ^ 2 + u * v + v ^ 2 = -48 * a ∧
      ((u - v) * (2 * u + v) * (u + 2 * v)) ^ 2 = (1728 * b) ^ 2 ∧
      (u * v * (u + v)) ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2)

def ComplexRootDifferenceLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → QuarticRootRelations a x y t →
    ∃ σ, c * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖rootDifferenceProduct t σ‖

def ComplexDifferenceBoundReduction : Prop := QuarticDifferenceIdentities → ComplexRootDifferenceLowerBound

def FinitePlaceRootDifferenceBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → QuarticRootRelations (a : F) x y t → ∀ v : HeightOneSpectrum (𝓞 F), ∃ σ,
      valuationOrder3 v (rootDifferenceProduct t σ) + valuationOrder3 v ((abcRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs : ℕ) : F) ≤
        valuationOrder3 v ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) + 4 * valuationOrder3 v (6 : F)

def FiniteDifferenceBoundReduction : Prop := QuarticDifferenceIdentities → FinitePlaceRootDifferenceBound

def RootDifferenceHeightLowerBound : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → QuarticRootRelations (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (abcRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (rootDifferenceProduct t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def RootDifferenceHeightReduction : Prop := ComplexRootDifferenceLowerBound → FinitePlaceRootDifferenceBound → QuarticDifferenceIdentities → RootDifferenceHeightLowerBound

end ArithmeticCore.Heights6
