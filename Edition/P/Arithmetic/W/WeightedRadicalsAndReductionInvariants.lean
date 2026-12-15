/- Reading edition
Defines weighted logarithmic radicals and local reduction conditions for Weierstrass
curves, together with normalized logarithmic sums for bad reduction, conductor exponents
and minimal discriminants.
-/

module
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain Real Module

open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def projectiveVanishingOrder (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def logNorm2 (v : HeightOneSpectrum (𝓞 F)) : ℝ := log (Ideal.absNorm v.asIdeal)

def localWeightedRadical (a b c : ℝ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  max 0 ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0)
    - a * max 0 (projectiveVanishingOrder v x : ℝ) - b * max 0 (projectiveVanishingOrder v (x - 1) : ℝ) - c *
        max 0 (-(projectiveVanishingOrder v x) : ℝ))

def weightedLogRadical (a b c : ℝ) (x : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), localWeightedRadical a b c v x * logNorm2 v) / finrank ℚ F

def HasIntegralCoeffs2 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
    v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1

def GoodReduction3 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, HasIntegralCoeffs2 v (C • W) ∧ v.valuation F (C • W).Δ = 1

def MultiplicativeReduction (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, HasIntegralCoeffs2 v (C • W) ∧
    v.valuation F (C • W).c₄ = 1 ∧ v.valuation F (C • W).Δ < 1

def reductionType (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if GoodReduction3 v W then 0 else if MultiplicativeReduction v W then 1 else 2

def conductorHeight2 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if GoodReduction3 v W then 0 else 1) * logNorm2 v) / finrank ℚ F

def normalizedLogConductor (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (reductionType v W : ℝ) * logNorm2 v) / finrank ℚ F

def minimalDiscriminantOrder (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ C : WeierstrassCurve.VariableChange F, HasIntegralCoeffs2 v (C • W) ∧
    projectiveVanishingOrder v (C • W).Δ = n}

def normalizedLogMinimalDiscriminant (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minimalDiscriminantOrder v W : ℝ) * logNorm2 v) / finrank ℚ F

end ArithmeticCore.ProjectiveVanishingOrders
