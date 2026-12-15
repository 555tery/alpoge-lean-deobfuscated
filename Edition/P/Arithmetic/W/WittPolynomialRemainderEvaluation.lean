/- Reading edition
Defines differential expressions from truncated Witt polynomials and proves that a
coefficient extracted by successive monic remainders commutes with base change.
-/

module
public import P.Arithmetic.W.WittBivariateEvaluationCoordinates
public import P.Arithmetic.B.BivariateOperatorsAndCoefficientIndices

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open Polynomial WittTwo
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def wittDerivativeBracket (G Q : (WittTwo p R)[X][Y]) : R[X][Y] :=
  derivative (reduceCoeffs2 G) ^ p * secondCoordPolynomial Q - derivative (reduceCoeffs2 Q) ^ p * secondCoordPolynomial G

def wittQuotientNumerator (G num den : (WittTwo p R)[X][Y]) : R[X][Y] :=
  wittDerivativeBracket G num * reduceCoeffs2 den ^ p - wittDerivativeBracket G den * reduceCoeffs2 num ^ p

variable (p R) in
structure WittRemainderData where
  G : (WittTwo p R)[X][Y]
  num : (WittTwo p R)[X][Y]
  den : (WittTwo p R)[X][Y]
  n : R[X]
  m : R[X]
  a : R[X]
  U : R[X][Y]

namespace WittRemainderData

def mapLattice (D : WittRemainderData p R) (f : R →+* S) : WittRemainderData p S where
  G := mapWittCoeffs f D.G
  num := mapWittCoeffs f D.num
  den := mapWittCoeffs f D.den
  n := D.n.map f
  m := D.m.map f
  a := D.a.map f
  U := D.U.map (mapRingHom f)

def scaledWittRemainderNumerator (D : WittRemainderData p R) (B : R[X][Y]) (r : ℕ) : R[X][Y] :=
  B * wittQuotientNumerator D.G D.num D.den * D.U ^ p * C (D.a ^ (3 * p) * D.n ^ (2 * p - r))

def value2 (D : WittRemainderData p R) (B : R[X][Y]) (r : ℕ) : R :=
  (((D.scaledWittRemainderNumerator B r * derivative (reduceCoeffs2 D.G)) %ₘ reduceCoeffs2 D.G).coeff
      ((reduceCoeffs2 D.G).natDegree - 1) %ₘ
    D.m ^ p).coeff ((D.m ^ p).natDegree - 1)

end WittRemainderData

theorem witt_derivative_bracket_map (f : R →+* S) (G Q : (WittTwo p R)[X][Y]) :
    wittDerivativeBracket (mapWittCoeffs f G) (mapWittCoeffs f Q) = (wittDerivativeBracket G Q).map (mapRingHom f) := by
  simp only [wittDerivativeBracket, reduce_map_witt_coeffs, second_coord_polynomial_map, derivative_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub]

theorem witt_quotient_numerator_map (f : R →+* S) (G num den : (WittTwo p R)[X][Y]) :
    wittQuotientNumerator (mapWittCoeffs f G) (mapWittCoeffs f num) (mapWittCoeffs f den) =
        (wittQuotientNumerator G num den).map (mapRingHom f) := by
  simp only [wittQuotientNumerator, witt_derivative_bracket_map, reduce_map_witt_coeffs, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub]

theorem WittRemainderData.map_value2 [Nontrivial S] (D : WittRemainderData p R) (hG : D.G.Monic) (hm : D.m.Monic) (f : R →+* S)
    (B : R[X][Y]) (r : ℕ) : f (D.value2 B r) = (D.mapLattice f).value2 (B.map (mapRingHom f)) r := by
  have hnum : (D.mapLattice f).scaledWittRemainderNumerator (B.map (mapRingHom f)) r =
      (D.scaledWittRemainderNumerator B r).map (mapRingHom f) := by
    simp only [WittRemainderData.scaledWittRemainderNumerator, WittRemainderData.mapLattice, witt_quotient_numerator_map,
        Polynomial.map_mul, Polynomial.map_pow,
      map_C, coe_mapRingHom]
  have hGBound3 : reduceCoeffs2 (D.mapLattice f).G = (reduceCoeffs2 D.G).map (mapRingHom f) := reduce_map_witt_coeffs f D.G
  have hGAux2 : (reduceCoeffs2 D.G).Monic := reduce_coeffs_monic hG
  have hmp : (D.m ^ p).Monic := hm.pow p
  simp only [WittRemainderData.value2, hnum, hGBound3, derivative_map, ← Polynomial.map_mul,
    ← Polynomial.map_modByMonic _ hGAux2, coeff_map, hGAux2.natDegree_map]
  simp only [WittRemainderData.mapLattice, ← Polynomial.map_pow, coe_mapRingHom, ← Polynomial.map_modByMonic _ hmp, coeff_map,
    hmp.natDegree_map]

end ArithmeticCore.FrobeniusProjectiveFiltration
