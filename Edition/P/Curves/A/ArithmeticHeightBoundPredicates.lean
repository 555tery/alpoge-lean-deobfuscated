/- Reading edition
Defines arithmetic height bounds for curves, divisors, polar forms, and polynomial roots,
together with coefficient sharpness and existence conditions for pairs.
-/

import P.GeometricBounds.P.PointedDifferentialStatements
import P.Curves.S.SharpnessOfFormHeightCoefficients
import P.Curves.P.PointedDivisorPairs

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

section
variable {F : Type} [Field F] [NumberField F]

def Pair.IsGoodOutside2 (P : Pair F) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.HasEtaleReductionAt (l.valuation F).valuationSubring

def bound (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

end

def DiscHeightAt2 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (x : C.RationalPoint2)
  j S, finrank ℚ F ≤ r → C.genus2 = g → IsExpansion2 x j → C.IsGoodOutside2 S →
    ArithmeticHeightBound g (regularOff2 j) (bound S (1 + ε) (1 + ε) B)

def PairHeightAt2 (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) j I S,
  finrank ℚ F ≤ r → P.C.genus2 = g → P.degree3 = n → IsExpansion2 P.x j → P.IsIdeal2 j I → P.IsGoodOutside2 S →
    DivisorHeightLe2 g I (bound S (1 + ε) (1 + ε) B)

def PoleHeightAt2 (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) j (y : Fin n → P.C.RationalPoint2) (χ : Fin n → regularOff2 j →ₐ[F] F) S, finrank ℚ F ≤ r →
  P.C.genus2 = g → IsExpansion2 P.x j → Function.Injective y → (P.Δ : Set P.C.X) = .range (fun i => (y i).centre2) →
  (∀ i, IsValue2 j (y i) (χ i)) → P.IsGoodOutside2 S → ∃ χ' : Fin n → extend2 (regularOff2 j) E →ₐ[E] E, SamePoints2 χ χ' ∧
    ∀ m : ℕ, 0 < m → PolarFormsLe2 m χ' (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def LineHeightWith2 (n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) u f (α : Fin n → E) S, finrank ℚ F ≤ r → P.IsPolynomial2 u f →
  f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.IsGoodOutside2 S → diffHeight2 α / finrank F E ≤ bound S a b B

def DifferenceHeightCoefficientsSharp : Prop := ∀ n : ℕ, 3 ≤ n → ∀ c < (1 : ℝ), ∀ c' B, ¬ LineHeightWith2 n 1 c c' B ∧
    ¬ LineHeightWith2 n n c' c B

def DegreeTwoPairsAndGoodOutside : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ g : ℕ, 0 < g → ∃ P : Pair F, P.C.genus2 = g ∧ P.degree3 = 2) ∧ ∀ P : Pair F, 0 < P.C.genus2 → ∃ S, P.IsGoodOutside2 S

end ArithmeticCore.SmoothCurveData
