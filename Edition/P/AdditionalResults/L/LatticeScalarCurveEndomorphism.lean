/- Reading edition
Derives scaling identities for the Weierstrass function and its derivative, then
constructs the curve endomorphism induced by a nonzero lattice-preserving scalar.
-/

import Mathlib
import P.AdditionalResults.L.LatticeQuotientIsogenyFormulas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.V.ShiftedXTranslationSums

noncomputable section

section InfiniteDepthScaling

variable (L : PeriodPair) (β : ℂ) (hβ : β ≠ 0)

def rescalePeriods : PeriodPair where
  ω₁ := β⁻¹ * L.ω₁
  ω₂ := β⁻¹ * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h' : s • L.ω₁ + t • L.ω₂ = 0 := by
      have := congrArg (fun x => β * x) h
      simp only [Complex.real_smul, mul_zero] at this ⊢
      rw [← this]; field_simp
    exact LinearIndependent.pair_iff.mp L.indep s t h'

theorem mem_rescaled_lattice_iff (z : ℂ) : z ∈ (rescalePeriods L β hβ).lattice ↔ β * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, rescalePeriods]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by
      have : z = β⁻¹ * (β * z) := by field_simp
      rw [this, ← h]; ring⟩

def rescaledLatticeEquiv : L.lattice ≃ (rescalePeriods L β hβ).lattice where
  toFun u := ⟨β⁻¹ * u, (mem_rescaled_lattice_iff L β hβ _).mpr (by rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]; exact u.2)⟩
  invFun w := ⟨β * w, (mem_rescaled_lattice_iff L β hβ _).mp w.2⟩
  left_inv u := by ext; simp only; field_simp
  right_inv w := by ext; simp only; field_simp

theorem weierstrass_p_mul_scalar (z : ℂ) :
    PeriodPair.weierstrassP L (β * z) = β⁻¹ ^ 2 * PeriodPair.weierstrassP (rescalePeriods L β hβ) z := by
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← (rescaledLatticeEquiv L β hβ).tsum_eq]
  congr 1
  funext u
  simp only [rescaledLatticeEquiv, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  have hb : β ^ 2 * (β ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hβ)
  linear_combination ((↑u : ℂ) ^ 2)⁻¹ * hb

theorem deriv_weierstrass_p_mul_scalar (z : ℂ) :
    PeriodPair.derivWeierstrassP L (β * z) =
      β⁻¹ ^ 3 * PeriodPair.derivWeierstrassP (rescalePeriods L β hβ) z := by
  unfold PeriodPair.derivWeierstrassP
  rw [mul_neg, ← tsum_mul_left, ← (rescaledLatticeEquiv L β hβ).tsum_eq]
  congr 2
  funext u
  simp only [rescaledLatticeEquiv, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  ring

theorem lattice_le_rescaled_of_stable (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : L.lattice ≤ (rescalePeriods L β hβ).lattice :=
  fun z hz => (mem_rescaled_lattice_iff L β hβ z).mpr (h z hz)

end InfiniteDepthScaling

end

end CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

namespace CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.V.ShiftedXTranslationSums

noncomputable section

section IsSpecialPoint

variable (l : ℂ) (L : PeriodPair) (hf : ad_cube_zero_real_cast L (legendreA2Coeff l) = f l) (β : ℂ)

def scalarPointMap (P : (legendreCurveAt l).toAffine.Point) : (legendreCurveAt l).toAffine.Point :=
  uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) (β * ((uniformization_add_ker_surjective l L hf).2.2 P).choose)

theorem scalar_point_map_uniformization (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    scalarPointMap l L hf β (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z) = uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) (β * z) := by
  obtain ⟨logHeight_add_le_add, hKer, hsurj⟩ := uniformization_add_ker_surjective l L hf
  have hc := (hsurj (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z)).choose_spec
  unfold scalarPointMap
  rw [uniformization_eq_iff_sub_mem l L logHeight_add_le_add hKer] at hc ⊢
  rw [← mul_sub]
  exact hBetaAux7 _ hc

def squareInterp (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (legendreCurveAt l).toAffine.Point →+ (legendreCurveAt l).toAffine.Point :=
  AddMonoidHom.mk' (scalarPointMap l L hf β) (by
    intro P Q
    obtain ⟨logHeight_add_le_add, hKer, hsurj⟩ := uniformization_add_ker_surjective l L hf
    obtain ⟨p, rfl⟩ := hsurj P
    obtain ⟨q, rfl⟩ := hsurj Q
    rw [← logHeight_add_le_add, scalar_point_map_uniformization l L hf β hBetaAux7, scalar_point_map_uniformization l L hf β hBetaAux7, scalar_point_map_uniformization l L hf β hBetaAux7, mul_add,
      logHeight_add_le_add])

theorem scalar_endomorphism_uniformization (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    squareInterp l L hf β hBetaAux7 (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z) = uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) (β * z) :=
  scalar_point_map_uniformization l L hf β hBetaAux7 z

end IsSpecialPoint

end

end CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

namespace CyclicIsogenyBounds.PeriodMethod

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent CyclicIsogenyBounds.V.ShiftedXTranslationSums

theorem exists_scalar_curve_endomorphism : CyclicIsogenyBounds.PeriodMethod.U.LatticeMultiplierRationalEndomorphism := by
  intro l L hf β hβ hBetaAux7
  obtain ⟨logHeight_add_le_add, hKer, hsurj⟩ := uniformization_add_ker_surjective l L hf
  obtain ⟨hHeightAdd, hKerSpec⟩ := ne_zero_and_ne_one2 l L logHeight_add_le_add hKer
  set L' := rescalePeriods L β hβ with hL'
  have hBetaSpec := lattice_le_rescaled_of_stable L β hβ hBetaAux7
  have hfin := finite_lattice_subgroup l L L' logHeight_add_le_add hKer hBetaSpec
  set cellSide := latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l) with hC4
  refine ⟨squareInterp l L hf β hBetaAux7, scalar_endomorphism_uniformization l L hf β hBetaAux7, ?_⟩
  set R : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) (β⁻¹ ^ 2) *
      (CyclicIsogenyBounds.V.translationSum l cellSide + algebraMap ℂ (RatFunc ℂ) (legendreA2Coeff l / 3)) - algebraMap ℂ (RatFunc ℂ) (legendreA2Coeff l / 3) with hR
  set D : ℂ[X] := ∏ T ∈ (nonzeroSubgroupPoints_finite l cellSide).toFinset, (X - C (pointX2 T)) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _)
  refine ⟨R.num * D, R.denom * D, mul_ne_zero (RatFunc.denom_ne_zero R) hD0, ?_⟩
  intro x y h hb
  rw [eval_mul] at hb
  obtain ⟨hdx, hyNe⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨z, hz⟩ := hsurj (.some x y h)
  have hzNotMem : z ∉ L.lattice := by
    intro hm
    rw [(hKer z).mpr hm] at hz
    cases hz
  obtain ⟨h1, e1⟩ := uniformization_eq_affine_of_off_lattice l L hKer z hzNotMem
  rw [e1] at hz
  simp only [Point.some.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  have hzNotMemPrime : z ∉ L'.lattice := by
    intro hm
    apply hyNe
    rw [hD, eval_prod]
    apply Finset.prod_eq_zero (i := uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z)
    · rw [mem_nonzero_toFinset]
      refine ⟨(mem_lattice_subgroup_iff l L L' logHeight_add_le_add _).mpr ⟨z, hm, rfl⟩, ?_⟩
      intro h0; exact hzNotMem ((hKer z).mp h0)
    · rw [e1]; simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have hBetaZNotMem : β * z ∉ L.lattice := fun hm => hzNotMemPrime ((mem_rescaled_lattice_iff L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := uniformization_eq_affine_of_off_lattice l L hKer (β * z) hBetaZNotMem
  have hSC : ∀ T ∈ cellSide, uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z ≠ CyclicIsogenyBounds.V.quarterMin l ℂ T := by
    intro T hT he
    rw [complex_base_change_point_eq_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_lattice_subgroup_iff l L L' logHeight_add_le_add T).mp hT
    have := (uniformization_eq_iff_sub_mem l L logHeight_add_le_add hKer z w).mp he
    exact hzNotMemPrime (by have h3 := L'.lattice.add_mem (hBetaSpec this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, hSameValue⟩ := translate_point_formula l cellSide (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z) hSC
  have hrep := evalPair_shiftedX l cellSide (pointX2 (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z)) (fun T hT => (hSameValue T hT).1)
  simp only [Algebra.algebraMap_self] at hrep
  have hRepSpec := hrep.eval_and_deriv_eq.1
  obtain ⟨p, q, hq, hpSpec, hv, -⟩ := hrep
  rw [e1] at hq hv hRepSpec
  simp only [pointX2] at hq hv hRepSpec
  have hqNe : q ≠ 0 := by rintro rfl; simp at hq
  have hREq : R = algebraMap ℂ[X] (RatFunc ℂ)
      (C (β⁻¹ ^ 2) * (p + C (legendreA2Coeff l / 3) * q) - C (legendreA2Coeff l / 3) * q) / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [hR, hpSpec]
    have := algebraMap_ratFunc_ne_zero hqNe
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have hEvalSpec := eval_algebraMap_div (RingHom.id ℂ) (hxPowPos L (legendreA2Coeff l) z)
    (C (β⁻¹ ^ 2) * (p + C (legendreA2Coeff l / 3) * q) - C (legendreA2Coeff l / 3) * q) q hq
  rw [← hREq] at hEvalSpec
  have ha := (finite_subgroup_and_rational_x l L L' hf hBetaSpec).2 z hzNotMemPrime
  have exists_frobenius_lift : hxPowPos L (legendreA2Coeff l) (β * z) =
      (R.num * D).eval (hxPowPos L (legendreA2Coeff l) z) / (R.denom * D).eval (hxPowPos L (legendreA2Coeff l) z) := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ hyNe]
    have hEvalEq : RatFunc.eval (RingHom.id ℂ) (hxPowPos L (legendreA2Coeff l) z) R =
        R.num.eval (hxPowPos L (legendreA2Coeff l) z) / R.denom.eval (hxPowPos L (legendreA2Coeff l) z) := rfl
    rw [← hEvalEq, hEvalSpec]
    rw [← hC4, hRepSpec, hv] at ha
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at ha hq ⊢
    rw [show hxPowPos L (legendreA2Coeff l) (β * z) = PeriodPair.weierstrassP L (β * z) - legendreA2Coeff l / 3 from rfl,
      weierstrass_p_mul_scalar L β hβ z, ← hL']
    generalize eval (hxPowPos L (legendreA2Coeff l) z) p = P0 at *
    generalize eval (hxPowPos L (legendreA2Coeff l) z) q = hQPos19 at *
    generalize PeriodPair.weierstrassP L' z = W at *
    have hW : W = P0 / hQPos19 + legendreA2Coeff l / 3 := by rw [← ha]; ring
    rw [hW]
    field_simp
  refine ⟨weierstrassY2 L (β * z), exists_frobenius_lift ▸ h2, ?_⟩
  have hPointEq : uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z = Point.some _ _ h := e1
  rw [← hPointEq, scalar_endomorphism_uniformization l L hf β hBetaAux7, e2]
  simp only [Point.some.injEq, and_true]
  exact exists_frobenius_lift

end CyclicIsogenyBounds.PeriodMethod
