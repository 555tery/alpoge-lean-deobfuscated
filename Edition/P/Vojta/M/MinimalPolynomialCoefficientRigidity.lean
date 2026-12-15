/- Reading edition
Defines rigidity of rational vectors under real and p-adic directional derivative bounds
and formulates this property for minimal polynomial coefficients.
-/

import P.Vojta.R.RationalMinorBoundsAndColoredPairs
import P.ExplicitBounds.E.EffectiveTangentAndPeriodHeightInputs

section

noncomputable section
namespace ArithmeticCore.V.ArithmeticRigidity
open StatementData MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

def segmentPoint {σ R : Type} [Fintype σ] [CommRing R] (e v : σ → R) (f : MvPolynomial σ ℤ) : R :=
  ∑ i, v i * aeval e (pderiv i f)

def PadicDirectionalDerivativeBound {σ : Type} [Fintype σ] (M : ℕ) (e v : σ → ℚ) (f : MvPolynomial σ ℤ) : Prop := ∀ q : ℕ, q.Prime →
  padicNorm q (segmentPoint e v f) ≤ padicNorm q (aeval e f) * if q ∣ M ∨ padicNorm q (aeval e f) = 1 then 1 else q

def DirectionalRigidity {σ : Type} [Fintype σ] (g M : ℕ) (e : σ → ℚ) : Prop := ∀ v : σ → ℚ,
  (∀ f, Bounded2 g f → g * |segmentPoint e v f| ≤ |aeval e f| ∧ PadicDirectionalDerivativeBound M e v f) → v = 0

variable (G : ℕ → ℕ)

def MinimalPolynomialRigidity2 : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) →
    ℂ), n ≤ g → ArithBounds.FieldCounting.MinimalConjugateVector m π z →
  DirectionalRigidity (G g) (m * (G g).factorial) fun i : Fin (minpoly ℚ (z 0)).natDegree => (minpoly ℚ (z 0)).coeff i

def MinimalPolynomialCoefficientBound : Prop := ∀ (n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (L : ℝ) (z : Fin (n + 1) → ℂ), 0 ≤ L →
  ArithBounds.FieldCounting.MinimalConjugateVector m π z → ‖z‖ ≤ Real.exp L → (minpoly ℚ (z 0)).natDegree ≤ n + 1 ∧
    ∀ i, ∃ a : ℤ, (minpoly ℚ (z 0)).coeff i = a ∧ |(a : ℝ)| ≤ Real.exp ((n + 1) * (L + 1))

end ArithmeticCore.V.ArithmeticRigidity
