import RationalAbc.Elimination.WittCharacterCoefficients

/-!
# Derivatives of a multiplicative Witt polynomial

Project 11, P.M81871:64–79 (w970369) and P.M62172:27–28
(w190906.w445809). Original mathematics: Alpöge–Anonymous–Claude.

Retain the original universal polynomial identity and extract the
coefficient in the second group of variables. The proof uses the
same two evaluations of the universal variables as the source.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {A : Type} [CommRing A]

-- Project 11 · P.M81871 · lines 64–79
theorem derivative_eq_coeff_mul_of_universal_eval
    {T : WittCoordinatePolynomial A dep}
    (h : ∀ x y : WittFamily p ι
      (WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep),
      evalWitt A dep (x + y) T = evalWitt A dep x T * evalWitt A dep y T)
    (I : WittMultiIndex dep) :
    wittDerivative p A I T = C (T.coeff I) * T := by
  let Base := WittCoordinatePolynomial A dep
  let Second := WittCoordinatePolynomial Base dep
  have h1 : evalWitt A dep
      (mapFamily (C : Base →+* Second) (wittVariables p dep A)) T = C T := by
    have hh := map_evalWitt (IsScalarTower.toAlgHom A Base Second)
      (wittVariables p dep A) T
    rw [evalWitt_variables] at hh
    exact hh.symm
  have h2 : evalWitt A dep (wittVariables p dep Base) T =
      MvPolynomial.map (C : A →+* Base) T := by
    have heq : evalWitt A dep (wittVariables p dep Base) =
        mapAlgHom (Algebra.ofId A Base) := by
      refine algHom_ext fun v => ?_
      rw [evalWitt_X, Coord.coeff_index, mapAlgHom_apply, map_X]
    rw [heq]
    rfl
  rw [wittDerivative_eq_coeff, expandAtSum, h, h1, h2, coeff_C_mul,
    MvPolynomial.coeff_map, mul_comm]

-- Project 11 · P.M62172 · lines 27–28
theorem WittMultiplicativePolynomial.derivative_eq_coeff_mul
    [Fintype ι] [DecidableEq ι] {T : WittCoordinatePolynomial A dep}
    (h : WittMultiplicativePolynomial p T) (I : WittMultiIndex dep) :
    wittDerivative p A I T = C (T.coeff I) * T :=
  derivative_eq_coeff_mul_of_universal_eval (h.add _) I

end RationalAbcReading.Elimination
