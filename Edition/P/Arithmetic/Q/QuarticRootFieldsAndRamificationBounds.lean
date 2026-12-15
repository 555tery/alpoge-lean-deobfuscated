/- Reading edition
Defines a discriminant and prime norm estimate and reduces existence of a quartic root
field of degree at most 24 with controlled ramification to root difference identities.
-/

module
public import P.Arithmetic.Q.QuarticRootDifferenceHeightReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height

def DiscriminantPrimeNormBound : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (abcRadical m) + C

def QuarticRootFieldExistence : Prop :=
  ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (t : Fin 4 → F), finrank ℚ F ≤ 24 ∧
      QuarticRootRelations (a : F) x y t ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → (p : ℤ) ∣ 2 * (4 * a ^ 3 + 27 * b ^ 2)

def QuarticRootFieldReduction : Prop := QuarticDifferenceIdentities → QuarticRootFieldExistence

end ArithmeticCore.Heights6
