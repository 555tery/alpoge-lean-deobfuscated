/- Reading edition
Defines a discriminant and degree dependent field constant and formulates coordinate
height bounds for rational and S-integral points under specified curve hypotheses.
-/

import P.Arithmetic.P.PlaneCurveGenusAndPoleHeightBounds

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField MvPolynomial Module PlaneModel2 IsDedekindDomain

def sourceFieldTerm (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55

def sourceMordell : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
  G.totalDegree ≤ δ → IrreducibleWithGenusAtLeastTwo (map i G) → (∀ m, StatementData.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → ∀ j,
    StatementData.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + sourceFieldTerm K)

def sourceSiegel : Prop := ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), G.totalDegree ≤ δ → sourceTypePrime (map i G) g n → 2 < 2 * g + n →
    (∀ m, StatementData.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      StatementData.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + sourceFieldTerm K)

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
