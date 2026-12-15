/- Reading edition
Defines uniform height and binary form radical bounds and combines a discriminant estimate
with a height inequality to obtain degree-independent conductor bounds.
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField IsDedekindDomain Module

def logRootDiscriminant (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def parameterBound4 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + logRootDiscriminant F)

def heightRadicalBound (ε : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    StatementData.ht x ≤ (1 + ε) * StatementData.logarithmicRadical2 x + parameterBound4 B F

def heightRadicalBoundFamily (B : ℕ → ℕ) : Prop := ∀ n : ℕ, heightRadicalBound (1 / (n + 1)) (B n)

def uniformHeightConductorFamily (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, StatementData.FieldInequalityAt d (1 / (n + 1)) (A n)

def SourceBounds : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, StatementData.FieldInequalityAt d ε A

def computableUniformHeightConductorBound : Prop := ∃ A : ℕ → ℕ, Computable A ∧ uniformHeightConductorFamily A

def binaryFormRadical {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def binaryFormRadicalBound (q : ℕ) (δ : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → B * H + parameterBound4 B F ≤ StatementData.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * StatementData.ht ((a : F) / b) ≤ binaryFormRadical q G a b

def binaryFormRadicalBoundFamily (B : ℕ → ℕ → ℕ) : Prop := ∀ q n : ℕ, 3 ≤ q → binaryFormRadicalBound q (1 / (n + 1)) (B q n)

def cubicRadicalImpliesHeightBound : Prop := ∀ n B : ℕ, binaryFormRadicalBound 3 (1 / ((n + 1 : ℕ) + 1)) B →
    heightRadicalBound (1 / (n + 1)) B

def heightRecursionDiscriminantBound : Prop := ∀ (B : ℕ) (F : Type) [Field F] [NumberField F],
  parameterBound4 B F ≤ (9 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|)

def heightRecursionProperties : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscriminant F ∧
  (∀ B B' : ℕ, B ≤ B' → parameterBound4 B F ≤ parameterBound4 B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ parameterBound4 B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscriminant F) ≤ parameterBound4 B F) ∧
  ∀ B c : ℕ, c * parameterBound4 B F ≤ parameterBound4 (c * B) F

theorem conductor_family_of_height_radical (h : heightRecursionDiscriminantBound) {B : ℕ → ℕ} (hB : heightRadicalBoundFamily B) :
    uniformHeightConductorFamily fun n => 9 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  have h2 := hB n F x h0 h1
  have h3 := h (B n) F
  linarith

end ArithmeticCore.NumberFields
