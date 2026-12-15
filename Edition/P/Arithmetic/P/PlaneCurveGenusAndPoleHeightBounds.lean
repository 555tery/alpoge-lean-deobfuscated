/- Reading edition
Defines plane curve function fields with prescribed genus and pole count and states
explicit bounds for S-integral points and positive-genus integral points.
-/

import P.Arithmetic.E.ExplicitPlaneCurveHeightStatement
import P.Arithmetic.E.EffectiveBivariateIntegerZeroBounds

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField MvPolynomial IntermediateField Module PlaneModel2 IsDedekindDomain

def sourceTypePrime (G : MvPolynomial (Fin 2) AlgNumbers) (g n : ℕ) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgNumbers Ω) (x y : Ω),
    Transcendental AlgNumbers x ∧ AlgNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ Genus2 Ω g ∧
      {v : IndexSet Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n

def sourceSiegel : Prop := ∀ (d δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), finrank ℚ K = d → G.totalDegree ≤ δ → sourceTypePrime (map i G) g n →
    2 < 2 * g + n → (∀ m, StatementData.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 →
    (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      StatementData.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) *
          (1 + H + Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

def positiveGenusIntegralPointBound : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized2 f δ H →
  sourceTypePrime (map (Int.castRingHom AlgNumbers) f) g n → 0 < g → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ dual_core_variant δ H

end ArithmeticCore.EffectiveDiophantineBounds
