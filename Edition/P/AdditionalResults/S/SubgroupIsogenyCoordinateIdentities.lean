/- Reading edition
Defines normalized rational coordinates for finite subgroup isogenies and formulates
translation identities, differential equations, subgroup uniqueness criteria and height
bounds.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section ModularRelations

variable {SampleDomain : Type*} [Field SampleDomain] [DecidableEq SampleDomain]

def hInvLogMulLe {W : WeierstrassCurve.Affine SampleDomain} : W.Point → SampleDomain
  | .zero => 0
  | .some _ y _ => y

variable (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point)

def translationSum : RatFunc SampleDomain :=
  RatFunc.X + ∑ᶠ T ∈ nonzeroSubgroupPoints l C,
    (algebraMap SampleDomain (RatFunc SampleDomain) ((derivative (f l)).eval (pointX2 T)) /
        (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) +
      2 * algebraMap SampleDomain (RatFunc SampleDomain) ((f l).eval (pointX2 T)) /
        (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) ^ 2)

def weightedPointHeight : RatFunc SampleDomain :=
  (translationSum l C + algebraMap SampleDomain (RatFunc SampleDomain) (legendreA2Coeff l / 3)) / (legendreSubgroupCard l C : RatFunc SampleDomain)

def twistedDerivative2 (ξ : RatFunc SampleDomain) : RatFunc SampleDomain :=
  2 * algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) * ratFuncDerivative ξ -
    algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (f l)) * ξ

def indicatorWeight : SampleDomain := l * ∏ᶠ T ∈ nonzeroSubgroupPoints l C, l / pointX2 T ^ 2

def subgroupHeightCoordinates : Fin 6 → SampleDomain := ![1, l, a l, P l C, Q l C, R l C]

abbrev quarterMin (L : Type*) [Field L] [Algebra SampleDomain L] [DecidableEq L] :
    (legendreCurveAt l).toAffine.Point →+ ((legendreCurveAt l).toAffine⁄L).Point :=
  Point.baseChange (W' := (legendreCurveAt l).toAffine) SampleDomain L

end ModularRelations

def NormalizedShiftedXDecomposition : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C],
    weightedPointHeight l C = RatFunc.X + algebraMap SampleDomain (RatFunc SampleDomain) (p l C) - M l (subgroupLogDerivative l C)

def ShiftedXTranslationSum : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra SampleDomain L] [DecidableEq L] (S : ((legendreCurveAt l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ quarterMin l L T) →
        RatFunc.eval (algebraMap SampleDomain L) (pointX2 S) (translationSum l C) =
          pointX2 S + ∑ᶠ T ∈ nonzeroSubgroupPoints l C, (pointX2 (S + quarterMin l L T) - algebraMap SampleDomain L (pointX2 T))

def ShiftedXDerivativeTranslationSum : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra SampleDomain L] [DecidableEq L] (S : ((legendreCurveAt l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ quarterMin l L T) →
        hInvLogMulLe S * RatFunc.eval (algebraMap SampleDomain L) (pointX2 S) (ratFuncDerivative (translationSum l C)) =
          ∑ᶠ T ∈ (C : Set (legendreCurveAt l).toAffine.Point), hInvLogMulLe (S + quarterMin l L T)

def SubgroupTranslationInvariance : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra SampleDomain L] [DecidableEq L] (S : ((legendreCurveAt l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ quarterMin l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap SampleDomain L) (pointX2 (S + quarterMin l L U)) (translationSum l C) =
            RatFunc.eval (algebraMap SampleDomain L) (pointX2 S) (translationSum l C) ∧
          hInvLogMulLe (S + quarterMin l L U) *
                   RatFunc.eval (algebraMap SampleDomain L) (pointX2 (S + quarterMin l L U)) (ratFuncDerivative (translationSum l C)) =
            hInvLogMulLe S * RatFunc.eval (algebraMap SampleDomain L) (pointX2 S) (ratFuncDerivative (translationSum l C))

def ShiftedXCubicIdentity : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C],
      algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) * ratFuncDerivative (translationSum l C) ^ 2 = aeval (translationSum l C) (g l C)

def NormalizedShiftedXCubicIdentity : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C],
      algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) * ratFuncDerivative (weightedPointHeight l C) ^ 2 =
        (legendreSubgroupCard l C : RatFunc SampleDomain) * aeval (weightedPointHeight l C) (normalizedQuotientCubic l C)

def TwistedDerivativeFactorization : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] (l : SampleDomain) (ξ : RatFunc SampleDomain),
    twistedDerivative2 l ξ = algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) * M l (ξ / algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l))

def AffineLinearImageRigidity : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (z : RatFunc SampleDomain) (α β : SampleDomain),
      M l z = algebraMap SampleDomain (RatFunc SampleDomain) α + algebraMap SampleDomain (RatFunc SampleDomain) β * RatFunc.X →
        z = 0 ∧ α = 0 ∧ β = 0

def SubgroupCoordinateDerivation : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] (δ : Derivation ℤ SampleDomain SampleDomain), δ l = 1 →
      ∀ i : Fin 5, δ (legendreFiveTuple l C i) = MvPolynomial.aeval (legendreFiveTuple l C) (D ℤ (MvPolynomial.X i))

def SubgroupDeterminedByData : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C C' : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] [Finite C'],
      legendreSubgroupCard l C = legendreSubgroupCard l C' → legendreFiveTuple l C = legendreFiveTuple l C' → C = C'

def MainBoundStatement : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C],
      MvPolynomial.aeval (legendreFiveTuple l C) (qCubeSubRSquare ℤ) ≠ 0

def SubgroupCoordinateGrowth : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C], Good (legendreFiveTuple l C)

def SubgroupCoordinateHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C],
      Height.logHeight (subgroupHeightCoordinates l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * affineHeight2 l + 25 * Real.log (6 * (legendreSubgroupCard l C : ℝ))

def SubgroupProductHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C], legendreAffineOrigin l hl ∉ C →
      affineHeight2 (indicatorWeight l C) ≤ 2 * affineHeight2 l + 20 * Real.log (2 * (legendreSubgroupCard l C : ℝ))

end

end CyclicIsogenyBounds.V
