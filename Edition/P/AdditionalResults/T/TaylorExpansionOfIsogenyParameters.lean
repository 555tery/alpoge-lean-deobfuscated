/- Reading edition
Combines local torsion coordinates and a derivation of the torsion relation to construct a
parameter derivation and identify Taylor expansions of the five isogeny parameters.
-/

import Mathlib
import P.AdditionalResults.L.LocalLegendreTorsionDefinitions
import P.AdditionalResults.U.UniqueExtensionOfDerivations
import P.AdditionalResults.T.TaylorHomomorphismsFromDerivations
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.S.SubgroupCoordinateResultsAssembly
import P.AdditionalResults.L.LocalTorsionResultsFromUnitBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.IsogenyParameterTaylor

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

theorem localization_isLocalRing : IsLocalRing (LevelVector O x1 theta_mem_projective_cone hx hy) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy)))

theorem localization_isScalarTower : IsScalarTower O (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) :=
  inferInstanceAs (IsScalarTower O (MvPolynomial (Fin 2) O) (Localization.AtPrime (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy)))

theorem localEval_algebraMap (q : MvPolynomial (Fin 2) O) :
    ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy) q) = evalPoint3 O x1 theta_mem_projective_cone hx hy q :=
  IsLocalization.lift_eq _ _

theorem coe_localEval_xA : ((ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (xA2 O x1 theta_mem_projective_cone hx hy) : O) : L) = x1 := by
  rw [xA2, localEval_algebraMap, evalPoint3, MvPolynomial.eval_X]; rfl

theorem coe_localEval_yA : ((ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (localY O x1 theta_mem_projective_cone hx hy) : O) : L) = theta_mem_projective_cone := by
  rw [localY, localEval_algebraMap, evalPoint3, MvPolynomial.eval_X]; rfl

theorem isUnit_of_localEval_isUnit (u : LevelVector O x1 theta_mem_projective_cone hx hy) (hu : IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy u)) : IsUnit u := by
  have := localization_isLocalRing O x1 theta_mem_projective_cone hx hy
  by_contra hn
  have hm : u ∈ IsLocalRing.maximalIdeal (LevelVector O x1 theta_mem_projective_cone hx hy) := hn
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy)] at hm
  have hle : Ideal.map (algebraMap (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy)) (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy) ≤
      RingHom.ker ((IsLocalRing.residue O).comp (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, localEval_algebraMap]
    exact hq
  have h0 := hle hm
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at h0
  exact h0 hu

end Ring

theorem map_ringInverse_of_isUnit {A E : Type} [CommRing A] [Field E] (α : A →+* E) (u : A) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem isUnit_ringInverse2 {A : Type} [CommRing A] (u : A) (hu : IsUnit u) : IsUnit (Ring.inverse u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Units.isUnit _

theorem deriv_ringInverse {A : Type} [CommRing A] (d : Derivation ℤ A A) (u : A) (hu : IsUnit u) :
    d (Ring.inverse u) = -(Ring.inverse u) ^ 2 * d u := by
  have h := congrArg d (Ring.mul_inverse_cancel u hu)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hi := Ring.inverse_mul_cancel u hu
  linear_combination (Ring.inverse u) * h - d (Ring.inverse u) * hi

def derivationTaylorHom {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L) :
    A →+* PowerSeries L where
  toFun := CyclicIsogenyBounds.G.derivationTaylorSeries D α
  map_one' := by
    obtain ⟨Φ, hΦ⟩ := (CyclicIsogenyBounds.G.taylor_hom_and_derivative A L D α).1
    rw [← hΦ, map_one]
  map_mul' a b := by
    obtain ⟨Φ, hΦ⟩ := (CyclicIsogenyBounds.G.taylor_hom_and_derivative A L D α).1
    simp only [← hΦ, map_mul]
  map_zero' := by
    obtain ⟨Φ, hΦ⟩ := (CyclicIsogenyBounds.G.taylor_hom_and_derivative A L D α).1
    rw [← hΦ, map_zero]
  map_add' a b := by
    obtain ⟨Φ, hΦ⟩ := (CyclicIsogenyBounds.G.taylor_hom_and_derivative A L D α).1
    simp only [← hΦ, map_add]

theorem taylorRingHom_apply {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A)
    (α : A →+* L) (b : A) : derivationTaylorHom D α b = CyclicIsogenyBounds.G.derivationTaylorSeries D α b := rfl

theorem legendreCubic_eval {R : Type*} [CommRing R] (l u : R) : (cubicFactor l).eval u = u * (u - 1) * (u - l) := by
  simp [cubicFactor]

theorem legendreCubic_derivative_eval {R : Type*} [CommRing R] (l u : R) :
    (derivative (cubicFactor l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [cubicFactor, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

theorem legendre_f_eval {E : Type} [Field E] (l u : E) : (CyclicIsogenyBounds.f l).eval u = u * (u - 1) * (u - l) := by
  simp [CyclicIsogenyBounds.f]

theorem legendre_f_derivative_eval {E : Type} [Field E] (l u : E) :
    (derivative (CyclicIsogenyBounds.f l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [CyclicIsogenyBounds.f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

end

end CyclicIsogenyBounds.L.IsogenyParameterTaylor

namespace CyclicIsogenyBounds.L.IsogenyParameterTaylor

open Polynomial WeierstrassCurve.Affine

noncomputable section

section EllipticTorsion

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

theorem map_localParameters_of_multiples {E : Type} [Field E] [DecidableEq E] (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (hNonsingularMultiples : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (legendreCurveAt (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy))
          (α (localY O x1 theta_mem_projective_cone hx hy)))
        (hi : (legendreCurveAt (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)
          (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : LevelVector O x1 theta_mem_projective_cone hx hy)) (hu2 : IsUnit (2 : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hNUnit3 : IsUnit (N : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hul : IsUnit (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1)))
    (h1 : (legendreCurveAt (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy)) (α (localY O x1 theta_mem_projective_cone hx hy)))
    (hOrderEq10 : addOrderOf (Point.some _ _ h1) = N) (i : Fin 5) :
    α (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) = legendreFiveTuple (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) i := by
  have hpos : 0 < N := by omega
  have hxi : ∀ i ∈ Finset.Ioo 0 N,
      pointX2 (i • Point.some _ _ h1) = α (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    obtain ⟨hNonsingular5, hi', he⟩ := hNonsingularMultiples i hi.1 hi.2
    have hSmulEq11 : i • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
    rw [hSmulEq11]
    rfl
  have hC : nonzeroSubgroupPoints (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) =
      ((Finset.Ioo 0 N).image (fun i => i • Point.some _ _ h1) : Set _) := by
    ext T
    simp only [nonzeroSubgroupPoints, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hT, hOrderBound⟩
      have hfin : IsOfFinAddOrder (Point.some _ _ h1) := by rw [← addOrderOf_pos_iff]; omega
      rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, hOrderEq10] at hT
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨k, ⟨?_, Finset.mem_range.1 hk⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hOrderBound
      · exact h0
    · rintro ⟨k, ⟨hKPos, hKLtN⟩, rfl⟩
      refine ⟨AddSubgroup.nsmul_mem_zmultiples _ k, ?_⟩
      obtain ⟨hNonsingular5, hi', he⟩ := hNonsingularMultiples k hKPos hKLtN
      have hSmulEq11 : k • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
      rw [hSmulEq11]
      exact Point.some_ne_zero _
  have hsum : ∀ φ : (legendreCurveAt (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Point → E,
      ∑ᶠ T ∈ nonzeroSubgroupPoints (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)), φ T =
        ∑ i ∈ Finset.Ioo 0 N, φ (i • Point.some _ _ h1) := by
    intro φ
    rw [hC, finsum_mem_coe_finset, Finset.sum_image]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    exact nsmul_injOn_Iio_addOrderOf (x := Point.some _ _ h1) (by rw [Set.mem_Iio, hOrderEq10]; exact hi.2)
      (by rw [Set.mem_Iio, hOrderEq10]; exact hj.2) hij
  have hsx : α (∑ i ∈ Finset.Ioo 0 N, (multipleCoords O x1 theta_mem_projective_cone hx hy i).1) = subgroupXSum (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, subgroupXSum, hsum]
    exact Finset.sum_congr rfl fun i hi => (hxi i hi).symm
  have hMapSumEq : α (∑ i ∈ Finset.Ioo 0 N, legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1) = subgroupDerivativeSum (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, subgroupDerivativeSum, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, legendreDerivativeAt, legendreCubic_derivative_eval, legendre_f_derivative_eval]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hMapEvalSum : α (∑ i ∈ Finset.Ioo 0 N, (2 * (cubicFactor (lA2 O x1 theta_mem_projective_cone hx hy)).eval (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 +
      (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 * legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)) = subgroupCubicMoment (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, subgroupCubicMoment, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, legendreDerivativeAt, legendreCubic_derivative_eval, legendre_f_derivative_eval, legendreCubic_eval, legendre_f_eval]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hn : ((legendreSubgroupCard (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) : ℕ) : E) = (N : E) := by
    rw [legendreSubgroupCard, Nat.card_zmultiples, hOrderEq10]
  have hMapInvThree : α (Ring.inverse 3) = (3 : E)⁻¹ := by rw [map_ringInverse_of_isUnit α _ hu3, map_ofNat]
  have hInv27 : α (Ring.inverse 27) = (27 : E)⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ (by convert hu3.pow 3 using 1; norm_num), map_ofNat]
  have hMapInvN : α (Ring.inverse (N : LevelVector O x1 theta_mem_projective_cone hx hy)) = (N : E)⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ hNUnit3, map_natCast]
  have hInvNine : α (Ring.inverse (9 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 2)) = (9 * (N : E) ^ 2)⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ ((by convert hu3.pow 2 using 1; norm_num : IsUnit (9 : LevelVector O x1 theta_mem_projective_cone hx hy)).mul (hNUnit3.pow 2))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have hMapInvTwoMulNCube : α (Ring.inverse (2 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 3)) = (2 * (N : E) ^ 3)⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ (hu2.mul (hNUnit3.pow 3))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have hAlphaInverse : α (Ring.inverse (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1))) = (2 * α (lA2 O x1 theta_mem_projective_cone hx hy) * (α (lA2 O x1 theta_mem_projective_cone hx hy) - 1))⁻¹ := by
    rw [map_ringInverse_of_isUnit α _ hul]
    simp only [map_mul, map_sub, map_ofNat, map_one]
  fin_cases i
  · rfl
  · show α (Ring.inverse (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1))) = CyclicIsogenyBounds.a (α (lA2 O x1 theta_mem_projective_cone hx hy))
    rw [hAlphaInverse, CyclicIsogenyBounds.a, one_div]
  · show α (((-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) * Ring.inverse 3 - ∑ i ∈ Finset.Ioo 0 N, (multipleCoords O x1 theta_mem_projective_cone hx hy i).1) *
        Ring.inverse (N : LevelVector O x1 theta_mem_projective_cone hx hy) + lA2 O x1 theta_mem_projective_cone hx hy) = CyclicIsogenyBounds.P (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_add, map_mul, map_sub, map_mul, hMapInvThree, hsx, hMapInvN, CyclicIsogenyBounds.P, CyclicIsogenyBounds.p, hn, CyclicIsogenyBounds.legendreA2Coeff]
    simp only [map_neg, map_add, map_one]
    ring
  · show α (((-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) ^ 2 - 3 * (lA2 O x1 theta_mem_projective_cone hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)) * Ring.inverse (9 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 2)) =
        CyclicIsogenyBounds.Q (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_mul, hInvNine, map_sub, map_mul, map_sub, map_mul, hMapSumEq, CyclicIsogenyBounds.Q, hn, CyclicIsogenyBounds.legendreA2Coeff]
    simp only [map_neg, map_add, map_one, map_pow, map_ofNat]
    ring
  · show α ((2 * (-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) ^ 3 * Ring.inverse 27 - (-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) * (lA2 O x1 theta_mem_projective_cone hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1) * Ring.inverse 3 +
        (-4 * (-(1 + lA2 O x1 theta_mem_projective_cone hx hy)) * ∑ i ∈ Finset.Ioo 0 N, legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 -
          7 * ∑ i ∈ Finset.Ioo 0 N, (2 * (cubicFactor (lA2 O x1 theta_mem_projective_cone hx hy)).eval (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 +
            (multipleCoords O x1 theta_mem_projective_cone hx hy i).1 * legendreDerivativeAt O x1 theta_mem_projective_cone hx hy (multipleCoords O x1 theta_mem_projective_cone hx hy i).1))) *
        Ring.inverse (2 * (N : LevelVector O x1 theta_mem_projective_cone hx hy) ^ 3)) = CyclicIsogenyBounds.R (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one, hInv27, hMapInvThree, hMapInvTwoMulNCube, hMapSumEq, hMapEvalSum]
    rw [CyclicIsogenyBounds.R, hn, CyclicIsogenyBounds.legendreA2Coeff]
    ring

theorem map_localParameters_of_coords_eq {E : Type} [Field E] [DecidableEq E] (α : LevelVector O x1 theta_mem_projective_cone hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (hNonsingularMultiples : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (legendreCurveAt (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (xA2 O x1 theta_mem_projective_cone hx hy))
          (α (localY O x1 theta_mem_projective_cone hx hy)))
        (hi : (legendreCurveAt (α (lA2 O x1 theta_mem_projective_cone hx hy))).toAffine.Nonsingular (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).1)
          (α (multipleCoords O x1 theta_mem_projective_cone hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : LevelVector O x1 theta_mem_projective_cone hx hy)) (hu2 : IsUnit (2 : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hNUnit3 : IsUnit (N : LevelVector O x1 theta_mem_projective_cone hx hy))
    (hul : IsUnit (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1)))
    (l' x' y' : E) (hl : α (lA2 O x1 theta_mem_projective_cone hx hy) = l') (hxx : α (xA2 O x1 theta_mem_projective_cone hx hy) = x')
    (hAlphaY : α (localY O x1 theta_mem_projective_cone hx hy) = y') (h' : (legendreCurveAt l').toAffine.Nonsingular x' y')
    (hOrderEq10 : addOrderOf (Point.some _ _ h') = N) (i : Fin 5) :
    α (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) = legendreFiveTuple l' (AddSubgroup.zmultiples (Point.some _ _ h')) i := by
  subst hl hxx hAlphaY
  exact map_localParameters_of_multiples O x1 theta_mem_projective_cone hx hy α N hN hNonsingularMultiples hu3 hu2 hNUnit3 hul h' hOrderEq10 i

end EllipticTorsion

end

end CyclicIsogenyBounds.L.IsogenyParameterTaylor

namespace CyclicIsogenyBounds.L.IsogenyParameterTaylor

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem map_aeval13 {A E : Type} [CommRing A] [CommRing E] (α : A →+* E) (v : Fin 5 → A)
    (g : MvPolynomial (Fin 5) ℤ) : α (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => α (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

theorem closure_variable_range_eq_top : Subring.closure (Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ)) = ⊤ := by
  have hClosureX : ∀ g : MvPolynomial (Fin 5) ℤ, g ∈ Subring.closure (Set.range MvPolynomial.X) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show MvPolynomial.C a = ((a : ℤ) : MvPolynomial (Fin 5) ℤ) by simp]
      exact intCast_mem _ a
    | add p q hp hq => exact Subring.add_mem _ hp hq
    | mul_X p i hp => exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)
  exact eq_top_iff.2 fun g _ => hClosureX g

theorem exists_derivation_of_add_leibniz {E : Type} [CommRing E] (δ : E → E) (logHeight_add_le_add : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : ∃ δ' : Derivation ℤ E E, ∀ a, δ' a = δ a := by
  let f : E →+ E := AddMonoidHom.mk' δ logHeight_add_le_add
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; simp only [one_mul, mul_one] at this
    linear_combination -this
  refine ⟨Derivation.mk' ⟨⟨δ, logHeight_add_le_add⟩, fun n a => ?_⟩ (fun a b => ?_), fun a => rfl⟩
  · exact map_zsmul f n a
  · simp only [smul_eq_mul]; exact hmul a b

section Main

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 theta_mem_projective_cone : L) (hx : x1 ∈ O) (hy : theta_mem_projective_cone ∈ O)

theorem exists_local_base_derivation : ∃ d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy), KillsBaseRing (O := O) d ∧
    d (xA2 O x1 theta_mem_projective_cone hx hy) = 0 ∧ d (localY O x1 theta_mem_projective_cone hx hy) = 1 := by
  haveI := localization_isScalarTower O x1 theta_mem_projective_cone hx hy
  obtain ⟨D', hD', -⟩ := CyclicIsogenyBounds.G.unique_derivation_localization O (MvPolynomial (Fin 2) O) (LevelVector O x1 theta_mem_projective_cone hx hy)
    (tensorCoordinate2 O x1 theta_mem_projective_cone hx hy).primeCompl (MvPolynomial.pderiv 1)
  refine ⟨D'.restrictScalars ℤ, fun c => ?_, ?_, ?_⟩
  · rw [Derivation.restrictScalars_apply]; exact D'.map_algebraMap c
  · rw [Derivation.restrictScalars_apply, xA2, hD', MvPolynomial.pderiv_X]; simp
  · rw [Derivation.restrictScalars_apply, localY, hD', MvPolynomial.pderiv_X]; simp

theorem local_derivation_taylor_expansion (N : ℕ) (d : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy)) (hDerivAdmissible : KillsBaseRing (O := O) d)
    (hdl : d (lA2 O x1 theta_mem_projective_cone hx hy) = 0) (hDerivUnit2 : IsUnit (d (hhMem O x1 theta_mem_projective_cone hx hy N)))
    (hw : IsUnit (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) (hTwoYUnit : IsUnit (2 * localY O x1 theta_mem_projective_cone hx hy)) :
    ∃ derivA2 : Derivation ℤ (LevelVector O x1 theta_mem_projective_cone hx hy) (LevelVector O x1 theta_mem_projective_cone hx hy), KillsBaseRing (O := O) derivA2 ∧
      derivA2 (lA2 O x1 theta_mem_projective_cone hx hy) = 1 ∧ derivA2 (hhMem O x1 theta_mem_projective_cone hx hy N) = 0 := by
  obtain ⟨e, hDerivSpec, hex, hDerivLocal⟩ := exists_local_base_derivation O x1 theta_mem_projective_cone hx hy
  have hDerivXProdZero : e (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1)) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hex]; simp
  have hDerivLambda : e (lA2 O x1 theta_mem_projective_cone hx hy) =
      -(2 * localY O x1 theta_mem_projective_cone hx hy * Ring.inverse (xA2 O x1 theta_mem_projective_cone hx hy * (xA2 O x1 theta_mem_projective_cone hx hy - 1))) := by
    rw [lA2, map_sub, hex, Derivation.leibniz, deriv_ringInverse e _ hw, hDerivXProdZero, Derivation.leibniz_pow, hDerivLocal]
    simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, mul_one]
    ring
  have hu : IsUnit (e (lA2 O x1 theta_mem_projective_cone hx hy)) := by
    rw [hDerivLambda]; exact (hTwoYUnit.mul (isUnit_ringInverse2 _ hw)).neg
  have hInvSmul2 : (Ring.inverse (e (lA2 O x1 theta_mem_projective_cone hx hy)) • e) (lA2 O x1 theta_mem_projective_cone hx hy) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  refine ⟨Ring.inverse (e (lA2 O x1 theta_mem_projective_cone hx hy)) • e -
    ((Ring.inverse (e (lA2 O x1 theta_mem_projective_cone hx hy)) • e) (hhMem O x1 theta_mem_projective_cone hx hy N) * Ring.inverse (d (hhMem O x1 theta_mem_projective_cone hx hy N))) • d,
    fun c => ?_, ?_, ?_⟩
  · rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, hDerivSpec c, hDerivAdmissible c]; simp
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hdl, mul_zero, sub_zero]
    exact Ring.inverse_mul_cancel _ hu
  · rw [Derivation.sub_apply, Derivation.smul_apply (r := _ * _), smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ hDerivUnit2, mul_one, sub_self]

end Main

theorem parameter_taylor_of_local_results (hStmtA : LocalTorsionCoordinates) (hStmtB : TorsionRelationDerivation) : TorsionParameterTaylorExpansion := by
  classical
  intro L _ _ _ lambdaConst x1 theta_mem_projective_cone h N O h5 hOrderEq10 hU hx hy
  obtain ⟨hx', hy', -, -, hTwoYUnit, -, hw, hStmtAux, hNonsingularMultiples⟩ := hStmtA L lambdaConst x1 theta_mem_projective_cone h N O h5 hOrderEq10 hU
  obtain ⟨d, hDerivAdmissible, -, -, hdl, -, hDerivProp, -, hTorsionSpec⟩ := hStmtB L lambdaConst x1 theta_mem_projective_cone h N O h5 hOrderEq10 hU hx hy
  have hdu : IsUnit (d (hhMem O x1 theta_mem_projective_cone hx hy N)) := isUnit_of_localEval_isUnit O x1 theta_mem_projective_cone hx hy _ hTorsionSpec
  refine ⟨local_derivation_taylor_expansion O x1 theta_mem_projective_cone hx hy N d hDerivAdmissible hdl hdu hw hTwoYUnit, ?_⟩
  intro derivA2 hStandard hDEstimate3 hDBound Φ
  have hUnitOfValOne : ∀ k : ℕ, O.valuation (k : L) = 1 → IsUnit (k : O) := fun k hk =>
    (O.valuation_eq_one_iff _).2 (by simpa using hk)
  have hUnitMap : ∀ k : ℕ, IsUnit (k : O) → IsUnit (k : LevelVector O x1 theta_mem_projective_cone hx hy) := fun k hk => by
    have := hk.map (algebraMap O (LevelVector O x1 theta_mem_projective_cone hx hy)); rwa [map_natCast] at this
  have hUnitTwoN : IsUnit ((2 * N : ℕ) : O) := hUnitOfValOne _ (by push_cast; exact hU.1)
  have hUnitTwo : IsUnit ((2 : ℕ) : O) := by
    rw [Nat.cast_mul] at hUnitTwoN; exact isUnit_of_mul_isUnit_left hUnitTwoN
  have hUnitTwoNCast : IsUnit (2 * (N : LevelVector O x1 theta_mem_projective_cone hx hy)) := by
    have := hUnitMap _ hUnitTwoN; push_cast at this; exact this
  have hu2 : IsUnit (2 : LevelVector O x1 theta_mem_projective_cone hx hy) := isUnit_of_mul_isUnit_left hUnitTwoNCast
  have hNUnit3 : IsUnit (N : LevelVector O x1 theta_mem_projective_cone hx hy) := isUnit_of_mul_isUnit_right hUnitTwoNCast
  have hu3 : IsUnit (3 : LevelVector O x1 theta_mem_projective_cone hx hy) := by
    have := hUnitMap 3 (hUnitOfValOne 3 (by rw [Nat.cast_ofNat]; exact hU.2.1)); rwa [Nat.cast_ofNat] at this
  have hul : IsUnit (2 * lA2 O x1 theta_mem_projective_cone hx hy * (lA2 O x1 theta_mem_projective_cone hx hy - 1)) := by
    apply isUnit_of_localEval_isUnit
    have ha : IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy)) :=
      (O.valuation_eq_one_iff _).2 (by rw [hStmtAux]; exact hU.2.2.1)
    have hSubOneUnit : IsUnit (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy) - 1) :=
      (O.valuation_eq_one_iff _).2 (by push_cast; rw [hStmtAux, Valuation.map_sub_swap]; exact hU.2.2.2)
    rw [show (2 : LevelVector O x1 theta_mem_projective_cone hx hy) = ((2 : ℕ) : LevelVector O x1 theta_mem_projective_cone hx hy) by norm_num, map_mul, map_mul, map_sub,
      map_natCast, map_one]
    exact (hUnitTwo.mul ha).mul hSubOneUnit
  let α0 : LevelVector O x1 theta_mem_projective_cone hx hy →+* L := (algebraMap O L).comp (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy)
  let S : LevelVector O x1 theta_mem_projective_cone hx hy →+* PowerSeries L := derivationTaylorHom derivA2 α0
  let α : LevelVector O x1 theta_mem_projective_cone hx hy →+* LaurentSeries L := (HahnSeries.ofPowerSeries ℤ L).comp S
  have hS : ∀ b, S b = Φ b := fun b => rfl
  have hPhiZero2 : Φ (hhMem O x1 theta_mem_projective_cone hx hy N) = 0 := by
    ext j
    show (PowerSeries.coeff j) (CyclicIsogenyBounds.G.derivationTaylorSeries derivA2 α0 (hhMem O x1 theta_mem_projective_cone hx hy N)) = 0
    rw [CyclicIsogenyBounds.G.derivationTaylorSeries, PowerSeries.coeff_mk]
    cases j with
    | zero =>
      show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (hhMem O x1 theta_mem_projective_cone hx hy N)) = 0
      rw [hDerivProp, map_zero, smul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, hDBound, Function.iterate_fixed (map_zero derivA2), map_zero, smul_zero]
  have hPhiLambda : Φ (lA2 O x1 theta_mem_projective_cone hx hy) = PowerSeries.C lambdaConst + PowerSeries.X := by
    ext j
    show (PowerSeries.coeff j) (CyclicIsogenyBounds.G.derivationTaylorSeries derivA2 α0 (lA2 O x1 theta_mem_projective_cone hx hy)) = _
    rw [CyclicIsogenyBounds.G.derivationTaylorSeries, PowerSeries.coeff_mk]
    rcases j with _ | _ | j
    · show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy)) = _
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_X, if_true]
      rw [show algebraMap O L (ground_dominates_ack_iterates O x1 theta_mem_projective_cone hx hy (lA2 O x1 theta_mem_projective_cone hx hy)) = lambdaConst from hStmtAux]
      simp
    · rw [Function.iterate_one, hDEstimate3, map_one]
      simp [PowerSeries.coeff_X]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hDEstimate3, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero derivA2), map_zero, smul_zero]
      simp [PowerSeries.coeff_X]
  have hLaurent2 := hNonsingularMultiples (LaurentSeries L) α
  obtain ⟨hT, -, -⟩ := hLaurent2 1 (by omega) (by omega)
  have hAlphaTorsionZero : α (hhMem O x1 theta_mem_projective_cone hx hy N) = 0 := by
    show HahnSeries.ofPowerSeries ℤ L (S (hhMem O x1 theta_mem_projective_cone hx hy N)) = 0
    rw [hS, hPhiZero2, map_zero]
  have hAlphaPrevEq : α (multipleCoords O x1 theta_mem_projective_cone hx hy (N - 1)).1 = α (xA2 O x1 theta_mem_projective_cone hx hy) := by
    have := hAlphaTorsionZero; rw [hhMem, map_sub, sub_eq_zero] at this; exact this
  obtain ⟨prevCoord, hia, hSubOneProp⟩ := hLaurent2 (N - 1) (by omega) (by omega)
  have hSmulSubOne : (N - 1) • Point.some _ _ hT = Point.some _ _ hia := hSubOneProp.symm
  obtain ⟨h1b, hib, hSubTwoProp⟩ := hLaurent2 (N - 2) (by omega) (by omega)
  have hSmulSubTwo : (N - 2) • Point.some _ _ hT = Point.some _ _ hib := hSubTwoProp.symm
  have hsplit : N • Point.some _ _ hT = (N - 1) • Point.some _ _ hT + Point.some _ _ hT := by
    rw [← succ_nsmul]; congr 1; omega
  have hSmulZero : N • Point.some _ _ hT = 0 := by
    rcases Y_eq_of_X_eq hia.1 hT.1 hAlphaPrevEq with hYEq | hYEq
    · exfalso
      have e1 : (N - 1) • Point.some _ _ hT = Point.some _ _ hT := by
        rw [hSmulSubOne]; simp only [Point.some.injEq]; exact ⟨hAlphaPrevEq, hYEq⟩
      have e2 : (N - 1) • Point.some _ _ hT = (N - 2) • Point.some _ _ hT + Point.some _ _ hT := by
        rw [← succ_nsmul]; congr 1; omega
      rw [e2, add_eq_right, hSmulSubTwo] at e1
      exact Point.some_ne_zero _ e1
    · have e1 : (N - 1) • Point.some _ _ hT = -Point.some _ _ hT := by
        rw [hSmulSubOne, Point.neg_some]; simp only [Point.some.injEq]; exact ⟨hAlphaPrevEq, hYEq⟩
      rw [hsplit, e1, neg_add_cancel]
  have hAddOrder : addOrderOf (Point.some _ _ hT) = N := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨hSmulZero, fun m hm hm0 => ?_⟩
    obtain ⟨multCoord, hi, he⟩ := hLaurent2 m hm0 hm
    have hSmulEq11 : m • Point.some _ _ hT = Point.some _ _ hi := he.symm
    rw [hSmulEq11]; exact Point.some_ne_zero _
  have hAlphaEval : ∀ i, α (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) =
      legendreFiveTuple (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) i :=
    map_localParameters_of_multiples O x1 theta_mem_projective_cone hx hy α N (by omega) hLaurent2 hu3 hu2 hNUnit3 hul hT hAddOrder
  have hAlphaZero2 : ∀ i, α0 (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) = legendreFiveTuple lambdaConst (AddSubgroup.zmultiples (Point.some _ _ h)) i :=
    map_localParameters_of_coords_eq O x1 theta_mem_projective_cone hx hy α0 N (by omega) (hNonsingularMultiples L α0) hu3 hu2 hNUnit3 hul lambdaConst x1 theta_mem_projective_cone hStmtAux
      (coe_localEval_xA O x1 theta_mem_projective_cone hx hy) (coe_localEval_yA O x1 theta_mem_projective_cone hx hy) h hOrderEq10
  obtain ⟨derivExt, hD0⟩ := exists_derivation_of_add_leibniz (E := PowerSeries L) (PowerSeries.derivative (R := L))
    (map_add _) (fun a b => by have h := (PowerSeries.derivative (R := L)).leibniz a b; simp only [smul_eq_mul] at h; exact h)
  obtain ⟨δ, hδ, -⟩ := @CyclicIsogenyBounds.G.unique_derivation_localization ℤ (PowerSeries L) (LaurentSeries L) _ _ _ (Ring.toIntAlgebra _) (Ring.toIntAlgebra _) _
    (by
      refine ⟨fun n a b => ?_⟩
      simp only [Algebra.smul_def]
      rw [map_zsmul, smul_mul_assoc])
    (Submonoid.powers PowerSeries.X) _ derivExt
  have hDeltaOfPowerSeries : ∀ a : PowerSeries L, δ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.derivative (R := L) a) := by
    intro a; rw [← hD0]; exact hδ a
  have hDerivFact := hDeltaOfPowerSeries
  have hAlphaCommDeriv : ∀ b, α (derivA2 b) = δ (α b) := by
    intro b
    show HahnSeries.ofPowerSeries ℤ L (CyclicIsogenyBounds.G.derivationTaylorSeries derivA2 α0 (derivA2 b)) =
      δ (HahnSeries.ofPowerSeries ℤ L (CyclicIsogenyBounds.G.derivationTaylorSeries derivA2 α0 b))
    rw [hDerivFact, (CyclicIsogenyBounds.G.taylor_hom_and_derivative _ L derivA2 α0).2 b]
  have hAlphaLambda : α (lA2 O x1 theta_mem_projective_cone hx hy) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.C lambdaConst + PowerSeries.X) := by
    show HahnSeries.ofPowerSeries ℤ L (S (lA2 O x1 theta_mem_projective_cone hx hy)) = _
    rw [hS, hPhiLambda]
  have hAlphaNonconst : ∀ c : L, α (lA2 O x1 theta_mem_projective_cone hx hy) ≠ HahnSeries.ofPowerSeries ℤ L (PowerSeries.C c) := by
    intro c hc
    rw [hAlphaLambda] at hc
    have := congrArg (PowerSeries.coeff 1) (HahnSeries.ofPowerSeries_injective hc)
    simp [PowerSeries.coeff_X] at this
  have hAlphaNeZero : α (lA2 O x1 theta_mem_projective_cone hx hy) ≠ 0 := by simpa using hAlphaNonconst 0
  have hAlphaNeOne : α (lA2 O x1 theta_mem_projective_cone hx hy) ≠ 1 := by simpa using hAlphaNonconst 1
  have hDeltaAlphaOne : δ (α (lA2 O x1 theta_mem_projective_cone hx hy)) = 1 := by
    rw [hAlphaLambda, hDerivFact, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add, map_one]
  haveI : CharZero (LaurentSeries L) :=
    charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective
  haveI : Finite (AddSubgroup.zmultiples (Point.some _ _ hT)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hAddOrder]; omega)
  have hV3 := CyclicIsogenyBounds.V.subgroup_coordinate_derivation_proof (LaurentSeries L) (α (lA2 O x1 theta_mem_projective_cone hx hy)) hAlphaNeZero hAlphaNeOne
    (AddSubgroup.zmultiples (Point.some _ _ hT)) δ hDeltaAlphaOne
  let Ψ : MvPolynomial (Fin 5) ℤ →+* PowerSeries L :=
    S.comp (MvPolynomial.aeval (R := ℤ) (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N)).toRingHom
  have hΨ : ∀ g, Ψ g = S (MvPolynomial.aeval (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N) g) := fun g => rfl
  have hgen : ∀ g ∈ Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ),
      PowerSeries.derivative (R := L) (Ψ g) = Ψ (D ℤ g) := by
    rintro _ ⟨i, rfl⟩
    rw [hΨ, hΨ, MvPolynomial.aeval_X]
    show PowerSeries.derivative (R := L) (CyclicIsogenyBounds.G.derivationTaylorSeries derivA2 α0 (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i)) = _
    rw [(CyclicIsogenyBounds.G.taylor_hom_and_derivative _ L derivA2 α0).2]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    show α (derivA2 (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i)) = α (MvPolynomial.aeval (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N) (D ℤ (MvPolynomial.X i)))
    have hf2 : (fun k => α (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N k)) =
        legendreFiveTuple (α (lA2 O x1 theta_mem_projective_cone hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) := funext hAlphaEval
    rw [hAlphaCommDeriv, hAlphaEval, hV3 i, map_aeval13, hf2]
  refine ⟨hPhiZero2, hPhiLambda, hT, hAddOrder, fun i => hAlphaEval i, fun i => ?_⟩
  have key := CyclicIsogenyBounds.G.taylor_uniqueness_on_generators (MvPolynomial (Fin 5) ℤ) L (D ℤ) _ closure_variable_range_eq_top Ψ hgen (MvPolynomial.X i)
  have hPsiX : Ψ (MvPolynomial.X i) = Φ (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N i) := by
    rw [hΨ, MvPolynomial.aeval_X]; rfl
  rw [← hPsiX, key]
  unfold CyclicIsogenyBounds.G.derivationTaylorSeries
  congr 1
  funext j
  congr 1
  rw [RingHom.comp_apply, hΨ]
  show PowerSeries.constantCoeff (CyclicIsogenyBounds.G.derivationTaylorSeries derivA2 α0 _) = _
  rw [CyclicIsogenyBounds.G.derivationTaylorSeries, PowerSeries.constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id, map_aeval13]
  have hf : (fun k => α0 (localIsogenyParameters O x1 theta_mem_projective_cone hx hy N k)) = legendreFiveTuple lambdaConst (AddSubgroup.zmultiples (Point.some _ _ h)) :=
    funext hAlphaZero2
  exact congrArg (fun v => MvPolynomial.aeval v ((⇑(D ℤ))^[j] (MvPolynomial.X i))) hf

end

end CyclicIsogenyBounds.L.IsogenyParameterTaylor

namespace CyclicIsogenyBounds.L

theorem torsion_parameter_taylor_expansion : TorsionParameterTaylorExpansion := IsogenyParameterTaylor.parameter_taylor_of_local_results local_torsion_coordinates torsion_relation_derivation

end CyclicIsogenyBounds.L
