import RationalAbc.Certificates.Derivative

/-!
# Change of coefficients in Witt derivatives

Project 11, P.M44118 (change of coefficients, w308340) and
P.M81871:15–19 (the integral structure constants).
Original mathematics: Alpöge–Anonymous–Claude.

The universal addition polynomials commute with maps of coefficient
rings. Consequently the coefficient of a derivative of a monomial
is obtained by transporting the corresponding integral coefficient.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {A B : Type} [CommRing A] [CommRing B]

private theorem map_variables_for_base_change
    (f : WittCoordinatePolynomial A dep →+* WittCoordinatePolynomial B dep)
    (hf : ∀ v, f (X v) = X v) :
    mapFamily f (wittVariables p dep A) = wittVariables p dep B := by
  funext l
  ext1 j
  rw [mapFamily, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [Coord.coeff_lt_depth hj, Coord.coeff_lt_depth hj, hf]
  · simp [wittVariables, hj]

theorem expandAtSum_map (f : A →+* B) (Q : WittCoordinatePolynomial A dep) :
    MvPolynomial.map (MvPolynomial.map f) (expandAtSum p dep A Q) =
      expandAtSum p dep B (MvPolynomial.map f Q) := by
  let g : WittCoordinatePolynomial A dep →+* WittCoordinatePolynomial B dep :=
    MvPolynomial.map f
  let h : WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep →+*
      WittCoordinatePolynomial (WittCoordinatePolynomial B dep) dep :=
    MvPolynomial.map g
  have hc : h.comp (C : WittCoordinatePolynomial A dep →+*
      WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep) =
      (C : WittCoordinatePolynomial B dep →+*
        WittCoordinatePolynomial (WittCoordinatePolynomial B dep) dep).comp g := by
    refine DFunLike.ext _ _ fun R => ?_
    change MvPolynomial.map g (C R) = C (g R)
    exact MvPolynomial.map_C g R
  change h (expandAtSum p dep A Q) = expandAtSum p dep B (g Q)
  have heq : h.comp (expandAtSum p dep A).toRingHom =
      (expandAtSum p dep B).toRingHom.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change h (expandAtSum p dep A (C a)) = expandAtSum p dep B (g (C a))
      simp [h, g, expandAtSum, evalWitt, aeval_C, algebraMap_eq]
    · intro v
      change h (expandAtSum p dep A (X v)) = expandAtSum p dep B (g (X v))
      rw [show g (X v) = X v from map_X _ _,
        RationalAbcReading.Auxiliary.expand_X, RationalAbcReading.Auxiliary.expand_X]
      rw [← WittVector.map_coeff, map_add, ← WittVector.map_comp]
      change (mapFamily (h.comp C) (wittVariables p dep A) v.1.1 +
        mapFamily h (wittVariables p dep (WittCoordinatePolynomial A dep)) v.1.1).coeff v.1.2 = _
      rw [hc, ← mapFamily_comp,
        map_variables_for_base_change g (fun u => map_X _ _),
        map_variables_for_base_change h (fun u => map_X _ _)]
  exact DFunLike.congr_fun heq Q

theorem wittDerivative_map (f : A →+* B) (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial A dep) :
    MvPolynomial.map f (wittDerivative p A I Q) =
      wittDerivative p B I (MvPolynomial.map f Q) := by
  rw [wittDerivative_eq_coeff, wittDerivative_eq_coeff, ← expandAtSum_map f Q,
    MvPolynomial.coeff_map]

-- Project 11 · P.M81871 · lines 11–19
def integralWittStructureConstant (p : ℕ) [Fact p.Prime]
    (I J L : WittMultiIndex dep) : ℤ :=
  (wittDerivative p ℤ J (monomial L 1)).coeff I

theorem wittStructureConstant_cast (I J L : WittMultiIndex dep) :
    (wittDerivative p A J (monomial L 1)).coeff I =
      (integralWittStructureConstant p I J L : A) := by
  have h := wittDerivative_map (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  have hm : MvPolynomial.map (Int.castRingHom A) (monomial L (1 : ℤ)) =
      monomial L (1 : A) := by
    rw [MvPolynomial.map_monomial, (Int.castRingHom A).map_one]
  rw [hm] at h
  rw [← h, MvPolynomial.coeff_map]
  rfl

end RationalAbcReading.Elimination
