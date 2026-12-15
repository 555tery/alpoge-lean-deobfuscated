/- Reading edition
Defines a partial enumeration by searching for a bounded splitting presentation and
decodes rational coordinate lists using a number field basis.
-/

import P.ExplicitBounds.A.AlgebraicHomomorphismsOfGeometricPoints
import P.Periods.P.ProjectiveEquationEncodingOfVarieties
import P.Periods.E.ExplicitPeriodEncodingSearch

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

open Finset Matrix Presentation3

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def searchPeriodEncodings (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (RawEncoding n)) :=
  (Nat.rfind fun B => Part.some (decide (ExistsBoundedPresentation2 T H B fun _ => True))).map (boundedEncodings2 T δ b k H)

def partialEncodingsOfHeightBound (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (RawEncoding n)) :=
  let S := heightSupportEncodingBound (b + n) (discriminantBound3 T δ b) E
  let k := (dimensionAdjustedFactorialBound (b + n) S).factorial
  searchPeriodEncodings T δ b k (presentationCoefficientBound (b + n) (discriminantBound3 T δ b) S + 2 * certificateDenominator b k ^ 2)

def partialPeriodEncodings (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (RawEncoding n)) :=
  partialEncodingsOfHeightBound T (uniformLevelHeightBound e C (b + n)) δ b

noncomputable def encodingCode {K : AlgebraicIntermediateField2} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : AlgebraicClosureRat :=
  (∑ i, v i • β i : K)

noncomputable def RawEncoding.toVarietyEncoding2 {K : AlgebraicIntermediateField2} (β : Module.Basis (Fin n) ℚ K) (x : RawEncoding n) :
    PeriodPolynomialCode :=
  (x.1.map (encodingCode β), x.2.map (·.map (Prod.map (encodingCode β) id)))

end Reduction24.PeriodEncodingEnumeration
