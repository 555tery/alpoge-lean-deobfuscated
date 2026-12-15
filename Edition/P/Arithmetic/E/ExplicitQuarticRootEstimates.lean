/- Reading edition
Defines complex and global lower bounds for quartic root differences, conductor and
cross-ratio estimates, and a discriminant bound involving prime ideal norms.
-/

module
public import P.Arithmetic.E.ExplicitExceptionalCubicBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6.ExplicitInequalities2

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height

def ComplexRootDifferenceLowerBound2 : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → QuarticRootRelations a x y t →
    ∃ σ, 1 / 2 * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖rootDifferenceProduct t σ‖

def ComplexBoundFromQuarticIdentities : Prop := QuarticDifferenceIdentities → ComplexRootDifferenceLowerBound2

def RootDifferenceHeightLowerBound2 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → QuarticRootRelations (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (abcRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (rootDifferenceProduct t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def HeightLowerBoundFromLocalBounds : Prop := ComplexRootDifferenceLowerBound2 → FinitePlaceRootDifferenceBound → QuarticDifferenceIdentities → RootDifferenceHeightLowerBound2 9

def RootConfigurationArithmeticBounds2 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → QuarticRootRelations (a : F) x y t →
      Function.Injective t ∧
      badPrimeConductor (rootsWithInfinity t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      crossRatioHeightSum (rootsWithInfinity t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def ConfigurationBoundsFromIdentities : Prop := QuarticDifferenceIdentities → RootConfigurationArithmeticBounds2 50400

def DiscriminantPrimeNormBound2 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (abcRadical m) + ((d ^ 3 + d ^ 2 : ℕ) : ℝ)

end ArithmeticCore.Heights6.ExplicitInequalities2
