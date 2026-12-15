/- Reading edition
Defines the logarithmic root discriminant, a degree-dependent height allowance, uniform
conductor bounds, and a normalized radical for binary form evaluations.
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariantsPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField IsDedekindDomain Module

def logRootDiscriminant (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def heightRecursion (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + logRootDiscriminant F)

def uniformHeightConductorFamily (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, StatementData.FieldInequalityAt d (1 / (n + 1)) (A n)

def binaryFormRadical {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a)
        (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end ArithmeticCore.NumberFields
