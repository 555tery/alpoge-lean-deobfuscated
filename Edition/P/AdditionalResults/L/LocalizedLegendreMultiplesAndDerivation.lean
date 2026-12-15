/- Reading edition
Uses torsion unit estimates to justify recursive Legendre addition in a localization and
constructs a derivation whose evaluated torsion relation derivative is −2Ny.
-/

import Mathlib
import P.AdditionalResults.L.LocalLegendreTorsionDefinitions
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.U.UniqueExtensionOfDerivations
import P.AdditionalResults.L.LegendreAdditionDerivationIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.LocalLegendreArithmetic

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem map_ringInverse_of_isUnit2 {E B : Type} [Field E] [CommRing B] (α : B →+* E) (u : B) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem point_congr {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    {h : W.Nonsingular a b} {h' : W.Nonsingular c d} (e1 : a = c) (e2 : b = d) :
    Point.some a b h = Point.some c d h' := by
  subst e1; subst e2; rfl

theorem exists_some_eq {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    (h' : W.Nonsingular c d) (e1 : a = c) (e2 : b = d) :
    ∃ hi : W.Nonsingular a b, Point.some a b hi = Point.some c d h' := by
  subst e1; subst e2; exact ⟨h', rfl⟩

theorem valuation_factors_eq_one_of_mul {L : Type} [Field L] (O : ValuationSubring L) (a b : L)
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : O.valuation (a * b) = 1) :
    O.valuation a = 1 ∧ O.valuation b = 1 := by
  rw [map_mul] at h
  have h1 : O.valuation a * O.valuation b ≤ O.valuation a * 1 := mul_le_mul' (le_refl _) hb
  have h2 : O.valuation a * O.valuation b ≤ 1 * O.valuation b := mul_le_mul' ha (le_refl _)
  rw [h, mul_one] at h1
  rw [h, one_mul] at h2
  exact ⟨le_antisymm ha h1, le_antisymm hb h2⟩

section ModularRelations

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

def evalToField : LevelVector O x1 theta_mem_projective_cone hx hy →+* L := (algebraMap O L).comp (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy)

theorem localEval_algebraMap (p : MvPolynomial (Fin 2) O) :
    ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (algebraMap _ (LevelVector O x1 theta_mem_projective_cone hx hy) p) = evalPoint3 O x1 theta_mem_projective_cone hx hy p := by
  unfold ground_dominates_ack_iterates; exact IsLocalization.lift_eq _ _

theorem evalToField_xA : evalToField O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) = x1 := by
  simp [evalToField, xA2, localEval_algebraMap, evalPoint3]

theorem evalToField_yA : evalToField O x1 theta_mem_projective_cone hx hy (localY O x1 theta_mem_projective_cone hx hy) = theta_mem_projective_cone := by
  simp [evalToField, localY, localEval_algebraMap, evalPoint3]

theorem isUnit_of_localEval_isUnit (a : LevelVector O x1 theta_mem_projective_cone hx hy) (h : IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy a)) : IsUnit a := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl a
  have hspec := IsLocalization.mk'_spec (LevelVector O x1 theta_mem_projective_cone hx hy) p s
  have hs : IsUnit (evalPoint3 O x1 theta_mem_projective_cone hx hy s) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hp : IsUnit (evalPoint3 O x1 theta_mem_projective_cone hx hy p) := by
    have := congrArg (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy) hspec
    rw [map_mul, localEval_algebraMap, localEval_algebraMap] at this
    rw [← this]; exact h.mul hs
  have hpc : p ∈ (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl := fun hm => by
    have h0 := RingHom.mem_ker.1 (show p ∈ RingHom.ker _ from hm)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hp h0
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (LevelVector O x1 theta_mem_projective_cone hx hy) (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy) p s).2 hpc

theorem isUnit_of_evalToField_valuation_one (a : LevelVector O x1 theta_mem_projective_cone hx hy) (h : O.valuation (evalToField O x1 theta_mem_projective_cone hx hy a) = 1) : IsUnit a :=
  isUnit_of_localEval_isUnit O x1 theta_mem_projective_cone hx hy a ((ValuationSubring.valuation_eq_one_iff O _).2 h)

theorem local_legendre_equation (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) :
    localY O x1 theta_mem_projective_cone hx hy ^ 2 = xA2 O x1 theta_mem_projective_cone hx hy ^ 3 - (1 + lA2 O x1 theta_mem_projective_cone hx hy) * xA2 O x1 theta_mem_projective_cone hx hy ^ 2 +
      lA2 O x1 theta_mem_projective_cone hx hy * xA2 O x1 theta_mem_projective_cone hx hy := by
  have h := Ring.mul_inverse_cancel _ hw
  unfold lA2
  linear_combination (-(localY O x1 theta_mem_projective_cone hx hy ^ 2)) * h

theorem legendreDerivativeAt_eq (u : LevelVector O x1 theta_mem_projective_cone hx hy) :
    legendreDerivativeAt O x1 theta_mem_projective_cone hx hy u = 3 * u ^ 2 - 2 * (1 + lA2 O x1 theta_mem_projective_cone hx hy) * u + lA2 O x1 theta_mem_projective_cone hx hy := by
  simp [legendreDerivativeAt, cubicFactor]; ring

theorem nonsingular_of_local_units {E : Type} [Field E] (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (l' : E)
    (hl : α (lA2 O x1 theta_mem_projective_cone hx hy) = l') (hTwoYUnit : IsUnit (2 * localY O x1 theta_mem_projective_cone hx hy))
    (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) :
    (legendreCurveAt l').toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy)) (α (localY O x1 theta_mem_projective_cone hx hy)) := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    have := congrArg α (local_legendre_equation O x1 theta_mem_projective_cone hx hy hw)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hl] at this
    simp only [legendreCurveAt, legendreA2Coeff]
    linear_combination this
  · have := (hTwoYUnit.map α).ne_zero
    rw [map_mul, map_ofNat] at this
    simpa [legendreCurveAt] using this

theorem map_multipleCoords_eq_nsmul {E : Type} [Field E] [DecidableEq E] (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (l' : E)
    (hl : α (lA2 O x1 theta_mem_projective_cone hx hy) = l') (hTwoYUnit : IsUnit (2 * localY O x1 theta_mem_projective_cone hx hy))
    (h1 : (legendreCurveAt l').toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy)) (α (localY O x1 theta_mem_projective_cone hx hy))) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((multipleCoords O x1 theta_mem_projective_cone hx hy j).1 - xA2 O x1 theta_mem_projective_cone hx hy)) →
      ∃ hi : (legendreCurveAt l').toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1)
          (α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2),
        Point.some _ _ hi = (n + 2) • Point.some _ _ h1 := by
  have hay : α (localY O x1 theta_mem_projective_cone hx hy) ≠ (legendreCurveAt l').toAffine.negY (α (xA2 O x1 theta_mem_projective_cone hx hy)) (α (localY O x1 theta_mem_projective_cone hx hy)) := by
    have h0 := (hTwoYUnit.map α).ne_zero
    rw [map_mul, map_ofNat] at h0
    simp only [negY, legendreCurveAt]
    intro h; apply h0; linear_combination h
  intro n
  induction n with
  | zero =>
    intro _
    show ∃ hi : (legendreCurveAt l').toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy 2).1) (α (multipleCoords O x1 theta_mem_projective_cone hx hy 2).2),
        Point.some _ _ hi = 2 • Point.some _ _ h1
    rw [two_nsmul, Point.add_self_of_Y_ne hay]
    have exists_automorphy_factor := slope_of_Y_ne (W := (legendreCurveAt l').toAffine) rfl hay
    apply exists_some_eq
    · show α ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (xA2 O x1 theta_mem_projective_cone hx hy) (xA2 O x1 theta_mem_projective_cone hx hy)
        (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy))) = _
      rw [exists_automorphy_factor, legendreDerivativeAt_eq]
      simp only [addX, negY, legendreWeierstrassCurve, legendreCurveAt, legendreA2Coeff, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, map_zero, map_ringInverse_of_isUnit2 α _ hTwoYUnit, hl]
      ring
    · show α ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY (xA2 O x1 theta_mem_projective_cone hx hy) (xA2 O x1 theta_mem_projective_cone hx hy)
        (localY O x1 theta_mem_projective_cone hx hy)
        (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy))) = _
      rw [exists_automorphy_factor, legendreDerivativeAt_eq]
      simp only [addY, negAddY, addX, negY, legendreWeierstrassCurve, legendreCurveAt, legendreA2Coeff, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_ofNat, map_zero, map_ringInverse_of_isUnit2 α _ hTwoYUnit, hl]
      ring
  | succ n ih =>
    intro hu
    obtain ⟨hi, hP⟩ := ih (fun j hj hjn => hu j hj (by omega))
    show ∃ hi : (legendreCurveAt l').toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).1)
        (α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).2), Point.some _ _ hi = (n + 2 + 1) • Point.some _ _ h1
    have hu2 := hu (n + 2) (by omega) (by omega)
    have hNonzero : α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 ≠ α (xA2 O x1 theta_mem_projective_cone hx hy) := by
      have h0 := (hu2.map α).ne_zero
      rw [map_sub] at h0
      exact sub_ne_zero.1 h0
    rw [succ_nsmul, ← hP, Point.add_of_X_ne hNonzero]
    have exists_automorphy_factor := slope_of_X_ne (W := (legendreCurveAt l').toAffine) (y₁ := α (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2)
      (y₂ := α (localY O x1 theta_mem_projective_cone hx hy)) hNonzero
    apply exists_some_eq
    · show α ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy)
        (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - localY O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy))) = _
      rw [exists_automorphy_factor]
      simp only [addX, legendreWeierstrassCurve, legendreCurveAt, legendreA2Coeff, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_zero, map_ringInverse_of_isUnit2 α _ hu2, hl]
      ring
    · show α ((legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy)
        (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2
        (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - localY O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy))) = _
      rw [exists_automorphy_factor]
      simp only [addY, negAddY, addX, negY, legendreWeierstrassCurve, legendreCurveAt, legendreA2Coeff, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_zero, map_ringInverse_of_isUnit2 α _ hu2, hl]
      ring

end ModularRelations

end

end CyclicIsogenyBounds.L.LocalLegendreArithmetic

namespace CyclicIsogenyBounds.L.LocalLegendreArithmetic

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Main

variable {L : Type} [Field L]

theorem valuation_natCast_le_one17 (O : ValuationSubring L) (n : ℕ) : O.valuation (n : L) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (natCast_mem O n)

theorem valuation_two_and_natCast_eq_one (O : ValuationSubring L) (N : ℕ) (hTwoUnit : O.valuation (2 * (N : L)) = 1) :
    O.valuation (2 : L) = 1 ∧ O.valuation (N : L) = 1 :=
  valuation_factors_eq_one_of_mul O 2 N (by exact_mod_cast valuation_natCast_le_one17 O 2) (valuation_natCast_le_one17 O N) hTwoUnit

theorem neg_point_of_y_zero {l a : L} (h : (legendreCurveAt l).toAffine.Nonsingular a 0) :
    -Point.some a 0 h = Point.some a 0 h := by
  rw [Point.neg_some]; exact point_congr rfl (by simp [negY, legendreCurveAt])

variable [DecidableEq L]

theorem even_smul_point_of_y_zero {l a : L} (h : (legendreCurveAt l).toAffine.Nonsingular a 0) (n : ℕ) :
    (2 * n) • Point.some a 0 h = 0 := by
  have h2 : Point.some a 0 h + Point.some a 0 h = 0 := by
    nth_rw 2 [← neg_point_of_y_zero h]; exact add_neg_cancel _
  rw [mul_nsmul, two_nsmul, h2, smul_zero]

variable [CharZero L]

theorem torsion_coords_mem_valuationSubring (hint : CyclicIsogenyBounds.C.torsionCoordinatesIntegral) (relativeMass x1 theta_mem_projective_cone : L) (h : (legendreCurveAt relativeMass).toAffine.Nonsingular x1 theta_mem_projective_cone) (N : ℕ)
    (O : ValuationSubring L) (hN : 5 ≤ N) (hOrderEq10 : addOrderOf (Point.some x1 theta_mem_projective_cone h) = N)
    (hU : HasGoodValuation O relativeMass N) : x1 ∈ O ∧ theta_mem_projective_cone ∈ O := by
  obtain ⟨hTwoUnit, -, hRelMassVal, hRest5⟩ := hU
  have hNsmulZero2 : N • Point.some x1 theta_mem_projective_cone h = 0 := hOrderEq10 ▸ addOrderOf_nsmul_eq_zero _
  have hP0 : Point.some x1 theta_mem_projective_cone h ≠ 0 := by simp
  obtain ⟨h1, h2⟩ := hint L O relativeMass N (by omega) hTwoUnit hRelMassVal hRest5 _ hNsmulZero2 hP0
  exact ⟨(O.valuation_le_one_iff x1).1 h1, (O.valuation_le_one_iff theta_mem_projective_cone).1 h2⟩

theorem local_torsion_units_and_eval (hYUnit2 : CyclicIsogenyBounds.C.torsionYUnitAwayFromTwoTorsion) (hdiff : CyclicIsogenyBounds.C.torsionXDifferenceUnit) (relativeMass x1 theta_mem_projective_cone : L)
    (h : (legendreCurveAt relativeMass).toAffine.Nonsingular x1 theta_mem_projective_cone) (N : ℕ) (O : ValuationSubring L) (hN : 5 ≤ N)
    (hOrderEq10 : addOrderOf (Point.some x1 theta_mem_projective_cone h) = N) (hU : HasGoodValuation O relativeMass N) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O) :
    O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧ O.valuation theta_mem_projective_cone = 1 ∧
      IsUnit (2 * localY O x1 theta_mem_projective_cone hx hy) ∧ IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) ∧
      evalToField O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy) = relativeMass ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((multipleCoords O x1 theta_mem_projective_cone hx hy i).1 - xA2 O x1 theta_mem_projective_cone hx hy) := by
  obtain ⟨P, hPEqSome⟩ : ∃ P, P = Point.some x1 theta_mem_projective_cone h := ⟨_, rfl⟩
  rw [← hPEqSome] at hOrderEq10
  obtain ⟨hTwoUnit, -, hRelMassVal, hRest5⟩ := hU
  have hMassNeZero : relativeMass ≠ 0 := by rintro rfl; simp at hRelMassVal
  have hMassNeOne : relativeMass ≠ 1 := by rintro rfl; simp at hRest5
  have hNPos : 0 < N := by omega
  have hNsmulZero2 : N • P = 0 := hOrderEq10 ▸ addOrderOf_nsmul_eq_zero _
  have hSmulNeZeroBelowN : ∀ i, 0 < i → i < N → i • P ≠ 0 := fun i h0 hi =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (hOrderEq10 ▸ hi)
  have hP0 : P ≠ 0 := by simpa using hSmulNeZeroBelowN 1 one_pos (by omega)
  obtain ⟨hValTwo5, -⟩ := valuation_two_and_natCast_eq_one O N hTwoUnit
  have hyv : O.valuation theta_mem_projective_cone = 1 := by
    have := hYUnit2 L O relativeMass N hNPos hTwoUnit hRelMassVal hRest5 P hNsmulZero2 hP0 (hSmulNeZeroBelowN 2 (by norm_num) (by omega))
    rw [hPEqSome] at this; exact this
  have hTwoTwoUnit : O.valuation (2 * (((2 * N : ℕ)) : L)) = 1 := by
    push_cast; rw [map_mul, hValTwo5, hTwoUnit, one_mul]
  have hValuationSubEqOne : ∀ (a : L) (ha : (legendreCurveAt relativeMass).toAffine.Nonsingular a 0), O.valuation (x1 - a) = 1 := by
    intro a ha
    have hQ := even_smul_point_of_y_zero ha N
    have hDoublePointZero : 2 • Point.some a 0 ha = 0 := by simpa using even_smul_point_of_y_zero ha 1
    have hNonzero : P ≠ Point.some a 0 ha := fun he => hSmulNeZeroBelowN 2 (by norm_num) (by omega) (by rw [he]; exact hDoublePointZero)
    have hne' : P ≠ -Point.some a 0 ha := by rw [neg_point_of_y_zero]; exact hNonzero
    have hPointNeZero : Point.some a 0 ha ≠ 0 := by intro h0; cases h0
    have hTorsion5 : (2 * N) • P = 0 := by rw [mul_nsmul', hNsmulZero2, smul_zero]
    have := hdiff L O relativeMass (2 * N) (by omega) hTwoTwoUnit hRelMassVal hRest5 _ _ hTorsion5 hQ hP0 hPointNeZero hNonzero hne'
    rw [hPEqSome] at this; exact this
  have hvx : O.valuation x1 = 1 := by simpa using hValuationSubEqOne 0 (legendre_nonsingular_origin hMassNeZero)
  have he1 : (legendreCurveAt relativeMass).toAffine.Nonsingular 1 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simp only [legendreCurveAt, legendreA2Coeff]; ring, Or.inl ?_⟩
    simp only [legendreCurveAt, legendreA2Coeff]
    intro hc; apply hMassNeOne; linear_combination hc
  have hSubOneUnit : O.valuation (x1 - 1) = 1 := hValuationSubEqOne 1 he1
  have hTwoYUnit : IsUnit (2 * localY O x1 theta_mem_projective_cone hx hy) := isUnit_of_evalToField_valuation_one O x1 theta_mem_projective_cone hx hy _
    (by rw [map_mul, map_ofNat, evalToField_yA, map_mul, hValTwo5, hyv, one_mul])
  have hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) := isUnit_of_evalToField_valuation_one O x1 theta_mem_projective_cone hx hy _
    (by rw [map_mul, map_sub, map_one, evalToField_xA, map_mul, hvx, hSubOneUnit, one_mul])
  have hl : evalToField O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy) = relativeMass := by
    have hx0 : x1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have hXSubOneNeZero : x1 - 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hSubOneUnit; exact zero_ne_one hSubOneUnit
    have he : theta_mem_projective_cone ^ 2 = x1 ^ 3 - (1 + relativeMass) * x1 ^ 2 + relativeMass * x1 := by
      have := (equation_iff x1 theta_mem_projective_cone).1 h.1
      simp only [legendreCurveAt, legendreA2Coeff] at this; linear_combination this
    unfold lA2
    rw [map_sub, map_mul, map_pow, map_ringInverse_of_isUnit2 _ _ hw, map_mul, map_sub, map_one, evalToField_xA, evalToField_yA, he]
    field_simp
    ring
  have hNonsingular5 := nonsingular_of_local_units O x1 theta_mem_projective_cone hx hy (evalToField O x1 theta_mem_projective_cone hx hy) relativeMass hl hTwoYUnit hw
  have hPointEq7 : Point.some _ _ hNonsingular5 = P := by rw [hPEqSome]; exact point_congr (evalToField_xA ..) (evalToField_yA ..)
  refine ⟨hvx, hSubOneUnit, hyv, hTwoYUnit, hw, hl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hIndexLower hiSecond
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hi, hPi⟩ := map_multipleCoords_eq_nsmul O x1 theta_mem_projective_cone hx hy (evalToField O x1 theta_mem_projective_cone hx hy) relativeMass hl hTwoYUnit hNonsingular5 j
      (fun j' hj' hjLt9 => IH j' (by omega) hj' (by omega))
    rw [hPointEq7] at hPi
    have hS : pointX2 ((j + 2) • P) = evalToField O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy (j + 2)).1 := by
      rw [← hPi]; rfl
    have hNsmulShiftZero : N • ((j + 2) • P) = 0 := by rw [smul_comm, hNsmulZero2, smul_zero]
    have hS0 := hSmulNeZeroBelowN (j + 2) (by omega) (by omega)
    have hST : (j + 2) • P ≠ P := fun he => hSmulNeZeroBelowN (j + 1) (by omega) (by omega)
      (by rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul] at he; exact add_eq_right.mp he)
    have hNeNeg3 : (j + 2) • P ≠ -P := fun he => hSmulNeZeroBelowN (j + 3) (by omega) (by omega)
      (by rw [show j + 3 = (j + 2) + 1 from rfl, succ_nsmul, he, neg_add_cancel])
    have hDiffResult := hdiff L O relativeMass N hNPos hTwoUnit hRelMassVal hRest5 _ _ hNsmulShiftZero hNsmulZero2 hS0 hP0 hST hNeNeg3
    rw [hS, hPEqSome] at hDiffResult
    apply isUnit_of_evalToField_valuation_one
    rw [map_sub, evalToField_xA]; exact hDiffResult

end Main

end

end CyclicIsogenyBounds.L.LocalLegendreArithmetic

namespace CyclicIsogenyBounds.L

open WeierstrassCurve.Affine

theorem local_torsion_coords_of_estimates (hint : CyclicIsogenyBounds.C.torsionCoordinatesIntegral) (hYUnit2 : CyclicIsogenyBounds.C.torsionYUnitAwayFromTwoTorsion) (hdiff : CyclicIsogenyBounds.C.torsionXDifferenceUnit) : CyclicIsogenyBounds.L.LocalTorsionCoordinates := by
  intro L _ _ _ relativeMass x1 theta_mem_projective_cone h N O hN hOrderEq10 hU
  obtain ⟨hx, hy⟩ := LocalLegendreArithmetic.torsion_coords_mem_valuationSubring hint relativeMass x1 theta_mem_projective_cone h N O hN hOrderEq10 hU
  obtain ⟨hvx, hSubOneUnit, -, hTwoYUnit, hw, hl, hu⟩ := LocalLegendreArithmetic.local_torsion_units_and_eval hYUnit2 hdiff relativeMass x1 theta_mem_projective_cone h N O hN hOrderEq10 hU hx hy
  refine ⟨hx, hy, hvx, hSubOneUnit, hTwoYUnit, hu, hw, hl, ?_⟩
  intro E _ _ α i hiBound3 hiSecond
  have h1 := LocalLegendreArithmetic.nonsingular_of_local_units O x1 theta_mem_projective_cone hx hy α _ rfl hTwoYUnit hw
  refine ⟨h1, ?_⟩
  rcases i with _ | _ | j
  · omega
  · exact ⟨h1, (one_nsmul _).symm⟩
  · exact LocalLegendreArithmetic.map_multipleCoords_eq_nsmul O x1 theta_mem_projective_cone hx hy α _ rfl hTwoYUnit h1 j (fun j' hj' hjLt9 => hu j' hj' (by omega))

end CyclicIsogenyBounds.L

namespace CyclicIsogenyBounds.L.LocalLegendreArithmetic

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Deriv

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

theorem exists_derivation_of_isUnit (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) :
    ∃ d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy), KillsBaseRing (O := O) d ∧
      d (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * localY O x1 theta_mem_projective_cone hx hy ∧
      d (localY O x1 theta_mem_projective_cone hx hy) = legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) := by
  let W : MvPolynomial (Fin 2) O := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  let polyDeriv : Derivation O (MvPolynomial (Fin 2) O) (MvPolynomial (Fin 2) O) :=
    MvPolynomial.mkDerivation O ![2 * MvPolynomial.X 1 * W,
      W * (3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0) +
        (1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 0 * W - MvPolynomial.X 1 ^ 2)]
  obtain ⟨D', hD', -⟩ := CyclicIsogenyBounds.G.unique_derivation_localization ℤ (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy)
    (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl (polyDeriv.restrictScalars ℤ)
  have hR : ∀ p, (polyDeriv.restrictScalars ℤ) p = polyDeriv p := fun _ => rfl
  have hMapXZeroEqXA : algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) (MvPolynomial.X 0) = xA2 O x1 theta_mem_projective_cone hx hy := rfl
  have hX1 : algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) (MvPolynomial.X 1) = localY O x1 theta_mem_projective_cone hx hy := rfl
  have h := Ring.mul_inverse_cancel _ hw
  refine ⟨Ring.inverse (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) • D', ?_, ?_, ?_⟩
  · intro c
    have : IsScalarTower O (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) :=
      inferInstanceAs (IsScalarTower O _ (Localization.AtPrime (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy)))
    rw [Derivation.smul_apply, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy), hD',
      hR, Derivation.map_algebraMap, map_zero, smul_zero]
  · rw [Derivation.smul_apply, ← hMapXZeroEqXA, hD', hR]
    simp only [polyDeriv, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, map_mul, map_sub, map_ofNat,
      map_one, hMapXZeroEqXA, hX1, smul_eq_mul]
    linear_combination (2 * localY O x1 theta_mem_projective_cone hx hy) * h
  · rw [Derivation.smul_apply, ← hX1, hD', hR]
    simp only [polyDeriv, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_ofNat, map_one, map_pow, map_add, hMapXZeroEqXA, hX1, smul_eq_mul]
    rw [legendreDerivativeAt_eq]
    unfold lA2
    linear_combination (xA2 O x1 theta_mem_projective_cone hx hy ^ 2 - xA2 O x1 theta_mem_projective_cone hx hy) * h

theorem derivation_lA_eq_zero (d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy)) (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)))
    (hdx : d (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * localY O x1 theta_mem_projective_cone hx hy)
    (hdy : d (localY O x1 theta_mem_projective_cone hx hy) = legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy)) :
    d (lA2 O x1 theta_mem_projective_cone hx hy) = 0 := by
  have h := Ring.mul_inverse_cancel _ hw
  have hDerivXMulSubOne : d (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) =
      (2 * xA2 O x1 theta_mem_projective_cone hx hy - 1) * (2 * localY O x1 theta_mem_projective_cone hx hy) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hdx]; simp only [smul_eq_mul]; ring
  have hdu := deriv_inverse_of_mul_eq_one d _ _ h
  rw [hDerivXMulSubOne] at hdu
  rw [legendreDerivativeAt_eq] at hdy
  unfold lA2 at hdy ⊢
  rw [map_sub, Derivation.leibniz, hdu, pow_two, Derivation.leibniz, hdx, hdy]
  simp only [smul_eq_mul]
  linear_combination (-2 * localY O x1 theta_mem_projective_cone hx hy) * h

theorem multipleCoords_deriv_and_equation (d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy)) (hTwoYUnit : IsUnit (2 * localY O x1 theta_mem_projective_cone hx hy))
    (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)))
    (hdx : d (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * localY O x1 theta_mem_projective_cone hx hy)
    (hdy : d (localY O x1 theta_mem_projective_cone hx hy) = 3 * xA2 O x1 theta_mem_projective_cone hx hy ^ 2 - 2 * (1 + lA2 O x1 theta_mem_projective_cone hx hy) * xA2 O x1 theta_mem_projective_cone hx hy +
      lA2 O x1 theta_mem_projective_cone hx hy)
    (hdl : d (lA2 O x1 theta_mem_projective_cone hx hy) = 0) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((multipleCoords O x1 theta_mem_projective_cone hx hy j).1 - xA2 O x1 theta_mem_projective_cone hx hy)) →
      d (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 = 2 * ((n + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 ∧
      d (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 = ((n + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) *
        (3 * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 ^ 2 - 2 * (1 + lA2 O x1 theta_mem_projective_cone hx hy) * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 +
          lA2 O x1 theta_mem_projective_cone hx hy) ∧
      (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 ^ 2 = (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 ^ 3 -
        (1 + lA2 O x1 theta_mem_projective_cone hx hy) * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 ^ 2 +
          lA2 O x1 theta_mem_projective_cone hx hy * (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx2 : (multipleCoords O x1 theta_mem_projective_cone hx hy 2).1 =
        (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy)) ^ 2 +
          (1 + lA2 O x1 theta_mem_projective_cone hx hy) - xA2 O x1 theta_mem_projective_cone hx hy - xA2 O x1 theta_mem_projective_cone hx hy := by
      show (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (xA2 O x1 theta_mem_projective_cone hx hy) (xA2 O x1 theta_mem_projective_cone hx hy)
        (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy)) = _
      simp only [addX, legendreWeierstrassCurve]; ring
    have hy2 : (multipleCoords O x1 theta_mem_projective_cone hx hy 2).2 =
        -((legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy)) *
          ((multipleCoords O x1 theta_mem_projective_cone hx hy 2).1 - xA2 O x1 theta_mem_projective_cone hx hy) + localY O x1 theta_mem_projective_cone hx hy) := by
      rw [show (multipleCoords O x1 theta_mem_projective_cone hx hy 2).2 = (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY (xA2 O x1 theta_mem_projective_cone hx hy)
          (xA2 O x1 theta_mem_projective_cone hx hy) (localY O x1 theta_mem_projective_cone hx hy)
          (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy)) from rfl,
        show (multipleCoords O x1 theta_mem_projective_cone hx hy 2).1 = (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (xA2 O x1 theta_mem_projective_cone hx hy)
          (xA2 O x1 theta_mem_projective_cone hx hy)
          (legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) * Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, legendreWeierstrassCurve]; ring
    have key := double_deriv_and_legendre_equation d (xA2 O x1 theta_mem_projective_cone hx hy) (localY O x1 theta_mem_projective_cone hx hy) (lA2 O x1 theta_mem_projective_cone hx hy)
      (Ring.inverse (2 * localY O x1 theta_mem_projective_cone hx hy)) _ _ _ (local_legendre_equation O x1 theta_mem_projective_cone hx hy hw)
      (Ring.mul_inverse_cancel _ hTwoYUnit) hdx hdy hdl (by rw [legendreDerivativeAt_eq]) hx2 hy2
    show d (multipleCoords O x1 theta_mem_projective_cone hx hy 2).1 = 2 * ((2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) * (multipleCoords O x1 theta_mem_projective_cone hx hy 2).2 ∧ _
    push_cast
    exact key
  | succ n ih =>
    intro hu
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj hjn => hu j hj (by omega))
    have ht := Ring.mul_inverse_cancel _ (hu (n + 2) (by omega) (by omega))
    have hx3 : (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).1 =
        (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - localY O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) ^ 2 +
          (1 + lA2 O x1 theta_mem_projective_cone hx hy) - (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy := by
      show (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy)
        (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - localY O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) = _
      simp only [addX, legendreWeierstrassCurve]; ring
    have hSecondCoordRecurrence : (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).2 =
        -((((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - localY O x1 theta_mem_projective_cone hx hy) *
          Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) *
          ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).1 - (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1) + (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2) := by
      rw [show (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).2 = (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addY
          (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy) (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2
          (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - localY O x1 theta_mem_projective_cone hx hy) *
            Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) from rfl,
        show (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 3)).1 = (legendreWeierstrassCurve (lA2 O x1 theta_mem_projective_cone hx hy)).toAffine.addX
          (multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 (xA2 O x1 theta_mem_projective_cone hx hy)
          (((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).2 - localY O x1 theta_mem_projective_cone hx hy) *
            Ring.inverse ((multipleCoords O x1 theta_mem_projective_cone hx hy (n + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, legendreWeierstrassCurve]; ring
    have key := derivation_on_point_sum d (xA2 O x1 theta_mem_projective_cone hx hy) (localY O x1 theta_mem_projective_cone hx hy) (lA2 O x1 theta_mem_projective_cone hx hy) _ _ _
      ((n + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) _ _ _ (local_legendre_equation O x1 theta_mem_projective_cone hx hy hw) h3 ht hdx hdy hdl h1 h2 rfl hx3 hSecondCoordRecurrence
    have hk : ((n + 1 + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) = ((n + 2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) + 1 := by push_cast; ring
    rw [hk]
    exact key

end Deriv

end

end CyclicIsogenyBounds.L.LocalLegendreArithmetic

namespace CyclicIsogenyBounds.L

open WeierstrassCurve.Affine

theorem torsion_derivation_of_unit_bounds (hYUnit2 : CyclicIsogenyBounds.C.torsionYUnitAwayFromTwoTorsion) (hdiff : CyclicIsogenyBounds.C.torsionXDifferenceUnit) : CyclicIsogenyBounds.L.TorsionRelationDerivation := by
  intro L _ _ _ relativeMass x1 theta_mem_projective_cone h N O hN hOrderEq10 hU hx hy
  obtain ⟨hvx, hSubOneUnit, hyv, hTwoYUnit, hw, hl, hu⟩ :=
    LocalLegendreArithmetic.local_torsion_units_and_eval hYUnit2 hdiff relativeMass x1 theta_mem_projective_cone h N O hN hOrderEq10 hU hx hy
  obtain ⟨d, hDerivSpec, hdx, hdy⟩ := LocalLegendreArithmetic.exists_derivation_of_isUnit O x1 theta_mem_projective_cone hx hy hw
  have hdl := LocalLegendreArithmetic.derivation_lA_eq_zero O x1 theta_mem_projective_cone hx hy d hw hdx hdy
  have hDyExpanded := hdy
  rw [LocalLegendreArithmetic.legendreDerivativeAt_eq] at hDyExpanded
  have hDerivAux2 := LocalLegendreArithmetic.multipleCoords_deriv_and_equation O x1 theta_mem_projective_cone hx hy d hTwoYUnit hw hdx hDyExpanded hdl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hNonsingular5 := LocalLegendreArithmetic.nonsingular_of_local_units O x1 theta_mem_projective_cone hx hy (LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy) relativeMass hl hTwoYUnit hw
  have hPointEq7 : Point.some _ _ hNonsingular5 = Point.some x1 theta_mem_projective_cone h :=
    LocalLegendreArithmetic.point_congr (LocalLegendreArithmetic.evalToField_xA ..) (LocalLegendreArithmetic.evalToField_yA ..)
  obtain ⟨hi, hPi⟩ := LocalLegendreArithmetic.map_multipleCoords_eq_nsmul O x1 theta_mem_projective_cone hx hy (LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy) relativeMass hl hTwoYUnit hNonsingular5 m
    (fun j hj hjm => hu j hj (by omega))
  have hNsmulZero2 : (m + 3) • Point.some x1 theta_mem_projective_cone h = 0 := hOrderEq10 ▸ addOrderOf_nsmul_eq_zero _
  have hneg : (m + 2) • Point.some x1 theta_mem_projective_cone h = -Point.some x1 theta_mem_projective_cone h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact hNsmulZero2
  rw [hPointEq7, hneg, Point.neg_some] at hPi
  obtain ⟨hX, hY⟩ := Point.some.inj hPi
  simp only [negY, legendreCurveAt, zero_mul, sub_zero] at hY
  have hh : hhMem O x1 theta_mem_projective_cone hx hy (m + 3) = (multipleCoords O x1 theta_mem_projective_cone hx hy (m + 2)).1 - xA2 O x1 theta_mem_projective_cone hx hy := rfl
  have hEvalDerivShift : LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy (d (hhMem O x1 theta_mem_projective_cone hx hy (m + 3))) = -2 * ((m + 3 : ℕ) : L) * theta_mem_projective_cone := by
    rw [hh, map_sub, (hDerivAux2 m (fun j hj hjm => hu j hj (by omega))).1, hdx]
    simp only [map_sub, map_mul, map_ofNat, map_natCast, LocalLegendreArithmetic.evalToField_yA, hY]
    push_cast; ring
  refine ⟨d, hDerivSpec, hdx, hdy, hdl, ?_, ?_, ?_, ?_⟩
  · intro i hiBound3 hiSecond
    rcases i with _ | _ | j
    · omega
    · show d (xA2 O x1 theta_mem_projective_cone hx hy) = 2 * ((1 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) * localY O x1 theta_mem_projective_cone hx hy ∧
        d (localY O x1 theta_mem_projective_cone hx hy) = ((1 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) * legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy)
      rw [hdx, hdy]; push_cast; ring_nf; exact ⟨trivial, trivial⟩
    · obtain ⟨e1, e2, -⟩ := hDerivAux2 j (fun j' hj' hjLt9 => hu j' hj' (by omega))
      rw [LocalLegendreArithmetic.legendreDerivativeAt_eq]
      exact ⟨e1, e2⟩
  · apply Subtype.ext
    have : LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy (hhMem O x1 theta_mem_projective_cone hx hy (m + 3)) = 0 := by
      rw [hh, map_sub, hX, LocalLegendreArithmetic.evalToField_xA, sub_self]
    exact this
  · exact hEvalDerivShift
  · rw [ValuationSubring.valuation_eq_one_iff]
    show O.valuation (LocalLegendreArithmetic.evalToField O x1 theta_mem_projective_cone hx hy (d (hhMem O x1 theta_mem_projective_cone hx hy (m + 3)))) = 1
    obtain ⟨hValTwo5, -⟩ := LocalLegendreArithmetic.valuation_two_and_natCast_eq_one O (m + 3) hU.1
    rw [hEvalDerivShift, show -2 * ((m + 3 : ℕ) : L) * theta_mem_projective_cone = -(2 * ((m + 3 : ℕ) : L) * theta_mem_projective_cone) by ring, Valuation.map_neg,
      map_mul, hU.1, hyv, one_mul]

end CyclicIsogenyBounds.L
