/- Reading edition
Defines localized Legendre coordinates, recursive point multiples and five isogeny
parameters, then formulates unit, derivation, Taylor expansion and torsion order
conditions.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def legendreWeierstrassCurve (l : R) : WeierstrassCurve R := { a₁ := 0, a₂ := -(1 + l), a₃ := 0, a₄ := l, a₆ := 0 }

def cubicFactor (l : R) : R[X] := X * (X - 1) * (X - Polynomial.C l)

end Ring

section ModularRelations

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

def evalPoint3 : MvPolynomial (Fin 2) O →+* O := MvPolynomial.eval ![⟨x1, hx⟩, ⟨theta_mem_projective_cone, hy⟩]

def tensorCoordinate2 : Ideal (MvPolynomial (Fin 2) O) :=
  RingHom.ker ((IsLocalRing.residue O).comp (evalPoint3 O x1 theta_mem_projective_cone hx hy))

instance tensorCoordinate2.isPrime_ker : (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).IsPrime := RingHom.ker_isPrime _

def LevelVector : Type := Localization.AtPrime (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy)

instance LevelVector.commRing2 : CommRing (LevelVector O x1 theta_mem_projective_cone hx hy) :=
  inferInstanceAs (CommRing (Localization.AtPrime (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy)))

instance LevelVector.instMvPolynomialAlgebra : Algebra (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) O) (Localization.AtPrime (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy)))

instance LevelVector.instValuationSubringAlgebra : Algebra O (LevelVector O x1 theta_mem_projective_cone hx hy) :=
  inferInstanceAs (Algebra O (Localization.AtPrime (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy)))

instance LevelVector.isLocalization2 : IsLocalization (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl (LevelVector O x1 theta_mem_projective_cone hx hy) :=
  inferInstanceAs (IsLocalization (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl
    (Localization.AtPrime (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy)))

def ground_dominates_ack_iterates : LevelVector O x1 theta_mem_projective_cone hx hy →+* O :=
  IsLocalization.lift (M := (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl) (g := evalPoint3 O x1 theta_mem_projective_cone hx hy) fun u =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 h0)

def xA2 : LevelVector O x1 theta_mem_projective_cone hx hy := algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) (MvPolynomial.X 0)

def localY : LevelVector O x1 theta_mem_projective_cone hx hy := algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) (MvPolynomial.X 1)

def lA2 : LevelVector O x1 theta_mem_projective_cone hx hy :=
  xA2 O x1 theta_mem_projective_cone hx hy - localY O x1 theta_mem_projective_cone hx hy ^ 2 * Ring.inverse (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))

def legendreDerivativeAt (u : LevelVector O x1 theta_mem_projective_cone hx hy) : LevelVector O x1 theta_mem_projective_cone hx hy := (derivative (cubicFactor (lA2 O x1 theta_mem_projective_cone hx hy))).eval u

noncomputable def multipleCoords : ℕ → LevelVector O x1 theta_mem_projective_cone hx hy × LevelVector O x1 theta_mem_projective_cone hx hy
  | 0 => (0, 0)
  | 1 => (xA2 O x1 theta_mem_projective_cone hx hy, localY O x1 theta_mem_projective_cone hx hy)
  | 2 =>
    let ℓ := legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy)
    ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (xA2 O x1 theta_mem_projective_cone hx hy) (xA2 O x1 theta_mem_projective_cone hx hy) ℓ,
      (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY (xA2 O x1 theta_mem_projective_cone hx hy) (xA2 O x1 theta_mem_projective_cone hx hy)
        (localY O x1 theta_mem_projective_cone hx hy) ℓ)
  | n + 3 =>
    let q := multipleCoords (n + 2)
    let ℓ := (q.2 - localY O x1 theta_mem_projective_cone hx hy) * Ring.inverse (q.1 - xA2 O x1 theta_mem_projective_cone hx hy)
    ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX q.1 (xA2 O x1 theta_mem_projective_cone hx hy) ℓ,
      (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY q.1 (xA2 O x1 theta_mem_projective_cone hx hy) q.2 ℓ)

def hhMem (N : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy := (multipleCoords O x1 theta_mem_projective_cone hx hy (N - 1)).1 - xA2 O x1 theta_mem_projective_cone hx hy

def localIsogenyParameters (N : ℕ) : Fin 5 → LevelVector O x1 theta_mem_projective_cone hx hy :=
  let l := lA2 O x1 theta_mem_projective_cone hx hy
  let x := fun i => (multipleCoords O x1 theta_mem_projective_cone hx hy i).1
  let a2 := -(1 + l)
  let interiorXSum := ∑ i ∈ Finset.Ioo 0 N, x i
  let t1 := ∑ i ∈ Finset.Ioo 0 N, legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (x i)
  let t2 := ∑ i ∈ Finset.Ioo 0 N, (2 * (cubicFactor l).eval (x i) + x i * legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (x i))
  let n : LevelVector O x1 theta_mem_projective_cone hx hy := N
  let p := (a2 * Ring.inverse 3 - interiorXSum) * Ring.inverse n
  let Q := (a2 ^ 2 - 3 * (l - 5 * t1)) * Ring.inverse (9 * n ^ 2)
  let R := (2 * a2 ^ 3 * Ring.inverse 27 - a2 * (l - 5 * t1) * Ring.inverse 3 +
      (-4 * a2 * t1 - 7 * t2)) * Ring.inverse (2 * n ^ 3)
  ![l, Ring.inverse (2 * l * (l - 1)), p + l, Q, R]

end ModularRelations

def HasGoodValuation {L : Type} [Field L] (O : ValuationSubring L) (relativeMass : L) (N : ℕ) : Prop :=
  O.valuation (2 * (N : L)) = 1 ∧ O.valuation (3 : L) = 1 ∧ O.valuation relativeMass = 1 ∧
    O.valuation (1 - relativeMass) = 1

def KillsBaseRing {L : Type} [Field L] {O : ValuationSubring L} {B : Type} [CommRing B] [Algebra O B]
    (d : Derivation ℤ B B) : Prop :=
  ∀ c : O, d (algebraMap O B c) = 0

abbrev toLaurentSeries3 {L : Type} [Field L] (φ : PowerSeries L) : LaurentSeries L := HahnSeries.ofPowerSeries ℤ L φ

def LocalTorsionCoordinates : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (relativeMass x1 theta_mem_projective_cone : L)
    (h : (legendreCurveAt relativeMass).toAffine.Nonsingular x1 theta_mem_projective_cone) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 theta_mem_projective_cone h) = N → HasGoodValuation O relativeMass N →
      ∃ (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O),
        O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧
        IsUnit (2 * localY O x1 theta_mem_projective_cone hx hy) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((multipleCoords O x1 theta_mem_projective_cone hx hy i).1 - xA2 O x1 theta_mem_projective_cone hx hy)) ∧
        IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) ∧
        ((ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy) : O) : L) = relativeMass ∧
        ∀ (E : Type) [Field E] [DecidableEq E] (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (i : ℕ), 0 < i → i < N →
          ∃ (h1 : (legendreCurveAt (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy))
              (α (localY O x1 theta_mem_projective_cone hx hy)))
            (hi : (legendreCurveAt (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)
              (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).2)),
            Point.some _ _ hi = i • Point.some _ _ h1

def TorsionRelationDerivation : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (relativeMass x1 theta_mem_projective_cone : L)
    (h : (legendreCurveAt relativeMass).toAffine.Nonsingular x1 theta_mem_projective_cone) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 theta_mem_projective_cone h) = N → HasGoodValuation O relativeMass N →
      ∀ (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O),
        ∃ d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy), KillsBaseRing (O := O) d ∧
          d (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * localY O x1 theta_mem_projective_cone hx hy ∧
          d (localY O x1 theta_mem_projective_cone hx hy) = legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) ∧
          d (lA2 O x1 theta_mem_projective_cone hx hy) = 0 ∧
          (∀ i : ℕ, 0 < i → i < N →
            d (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 = 2 * (i : LevelVector O x1 theta_mem_projective_cone hx hy) * (multipleCoords O x1 theta_mem_projective_cone hx hy i).2 ∧
            d (multipleCoords O x1 theta_mem_projective_cone hx hy i).2 = (i : LevelVector O x1 theta_mem_projective_cone hx hy) * legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1) ∧
          ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (hhMem O x1 theta_mem_projective_cone hx hy N) = 0 ∧
          ((ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (d (hhMem O x1 theta_mem_projective_cone hx hy N)) : O) : L) = -2 * (N : L) * theta_mem_projective_cone ∧
          IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (d (hhMem O x1 theta_mem_projective_cone hx hy N)))

open Classical in
def TorsionParameterTaylorExpansion : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (relativeMass x1 theta_mem_projective_cone : L)
    (h : (legendreCurveAt relativeMass).toAffine.Nonsingular x1 theta_mem_projective_cone) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 theta_mem_projective_cone h) = N → HasGoodValuation O relativeMass N →
      ∀ (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O),
        (∃ derivA2 : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy), KillsBaseRing (O := O) derivA2 ∧
          derivA2 (lA2 O x1 theta_mem_projective_cone hx hy) = 1 ∧ derivA2 (hhMem O x1 theta_mem_projective_cone hx hy N) = 0) ∧
        ∀ derivA2 : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy), KillsBaseRing (O := O) derivA2 →
          derivA2 (lA2 O x1 theta_mem_projective_cone hx hy) = 1 → derivA2 (hhMem O x1 theta_mem_projective_cone hx hy N) = 0 →
            let Φ := CyclicIsogenyBounds.G.derivationTaylorSeries derivA2 ((algebraMap O L).comp (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy))
            Φ (hhMem O x1 theta_mem_projective_cone hx hy N) = 0 ∧
            Φ (lA2 O x1 theta_mem_projective_cone hx hy) = PowerSeries.C relativeMass + PowerSeries.X ∧
            ∃ hT : (legendreCurveAt (toLaurentSeries3 (Φ (lA2 O x1 theta_mem_projective_cone hx hy)))).toAffine.Nonsingular
                (toLaurentSeries3 (Φ (xA2 O x1 theta_mem_projective_cone hx hy))) (toLaurentSeries3 (Φ (localY O x1 theta_mem_projective_cone hx hy))),
              addOrderOf (Point.some _ _ hT) = N ∧
              (∀ i : Fin 5, toLaurentSeries3 (Φ (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i)) =
                legendreFiveTuple (toLaurentSeries3 (Φ (lA2 O x1 theta_mem_projective_cone hx hy))) (AddSubgroup.zmultiples (Point.some _ _ hT)) i) ∧
              ∀ i : Fin 5, Φ (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) = PowerSeries.mk fun j =>
                ((Nat.factorial j : ℚ)⁻¹) • MvPolynomial.aeval
                  (legendreFiveTuple relativeMass (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h))) ((⇑(D ℤ))^[j] (MvPolynomial.X i))

def GramDeterminantBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (N k : ℕ)
    (relativeMass x1 theta_mem_projective_cone l' xImg yImg : F) (h : (legendreCurveAt relativeMass).toAffine.Nonsingular x1 theta_mem_projective_cone)
    (h' : (legendreCurveAt l').toAffine.Nonsingular xImg yImg),
    5 ≤ N → addOrderOf (Point.some x1 theta_mem_projective_cone h) = N → addOrderOf (Point.some xImg yImg h') = N →
    Core.adicAbs2 w (2 * (N : F)) = 1 → Core.adicAbs2 w 3 = 1 → Core.adicAbs2 w (k.factorial : F) = 1 →
    Core.adicAbs2 w relativeMass = 1 → Core.adicAbs2 w (1 - relativeMass) = 1 → Core.adicAbs2 w l' = 1 → Core.adicAbs2 w (1 - l') = 1 →
    Core.adicAbs2 w (xImg - x1) < 1 → Core.adicAbs2 w (yImg - theta_mem_projective_cone) < 1 → l' ≠ relativeMass →
      Core.TaylorCongruence w (legendreFiveTuple relativeMass (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)))
        (legendreFiveTuple l' (AddSubgroup.zmultiples (Point.some xImg yImg h'))) k

def hCoordBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (N M : ℕ) (relativeMass x1 theta_mem_projective_cone : F)
    (h : (legendreCurveAt relativeMass).toAffine.Nonsingular x1 theta_mem_projective_cone),
    relativeMass ≠ 0 → relativeMass ≠ 1 → 5 ≤ N → addOrderOf (Point.some x1 theta_mem_projective_cone h) = N →
      Core.holdsAfterForwardStep (legendreFiveTuple relativeMass (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h))) M → N ≤ 16 * M ^ 9

end

end CyclicIsogenyBounds.L
