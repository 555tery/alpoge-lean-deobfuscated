/- Reading edition
Proves the shifted abscissa rational function satisfies the Legendre cubic differential
identity by clearing denominators and showing the residual has valuation below one at
every place where X is small.
-/

import Mathlib
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.S.ShiftedXTranslationSumFormulas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V.ShiftedXCubicProof

open Polynomial

noncomputable section

section HasBoundedAnnihilatingPolynomial

variable {SampleDomain : Type} [Field SampleDomain]

local notation "alg" => algebraMap SampleDomain[X] (RatFunc SampleDomain)

theorem num_mul_eq_mul_denom (p q : SampleDomain[X]) (hq : q ≠ 0) :
    (alg p / alg q).num * q = p * (alg p / alg q).denom := by
  have h := RatFunc.num_div_denom (alg p / alg q)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    (RatFunc.algebraMap_ne_zero hq)] at h
  rw [← map_mul, ← map_mul] at h
  exact IsFractionRing.injective SampleDomain[X] (RatFunc SampleDomain) h

theorem ratFuncDerivative_div2 (p q : SampleDomain[X]) (hq : q ≠ 0) :
    CyclicIsogenyBounds.ratFuncDerivative (alg p / alg q) = alg (derivative p * q - p * derivative q) / (alg q) ^ 2 := by
  set z := alg p / alg q
  have h1 := num_mul_eq_mul_denom p q hq
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero _
  unfold CyclicIsogenyBounds.ratFuncDerivative
  rw [div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq))]
  simp only [← map_pow, ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h2 - (derivative z.denom * q + z.denom * derivative q) * h1

theorem rep (z : RatFunc SampleDomain) : z = alg z.num / alg z.denom := (RatFunc.num_div_denom z).symm

theorem ratFuncDerivative_add (x y : RatFunc SampleDomain) :
    CyclicIsogenyBounds.ratFuncDerivative (x + y) = CyclicIsogenyBounds.ratFuncDerivative x + CyclicIsogenyBounds.ratFuncDerivative y := by
  have hx := RatFunc.denom_ne_zero x
  have hy := RatFunc.denom_ne_zero y
  have e : x + y = alg (x.num * y.denom + y.num * x.denom) / alg (x.denom * y.denom) := by
    conv_lhs => rw [rep x, rep y]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hx) (RatFunc.algebraMap_ne_zero hy)]
    simp only [map_add, map_mul]
    ring
  have ex : CyclicIsogenyBounds.ratFuncDerivative x = CyclicIsogenyBounds.ratFuncDerivative (alg x.num / alg x.denom) := by rw [← rep x]
  have hNumDenomRep : CyclicIsogenyBounds.ratFuncDerivative y = CyclicIsogenyBounds.ratFuncDerivative (alg y.num / alg y.denom) := by rw [← rep y]
  rw [e, ex, hNumDenomRep, ratFuncDerivative_div2 _ _ hx, ratFuncDerivative_div2 _ _ hy, ratFuncDerivative_div2 _ _ (mul_ne_zero hx hy)]
  have hx' := RatFunc.algebraMap_ne_zero hx
  have hy' := RatFunc.algebraMap_ne_zero hy
  simp only [derivative_mul, derivative_add, map_add, map_mul, map_sub]
  field_simp
  ring

theorem ratFuncDerivative_zero : CyclicIsogenyBounds.ratFuncDerivative (0 : RatFunc SampleDomain) = 0 := by
  simp [CyclicIsogenyBounds.ratFuncDerivative]

def ratFuncDerivativeHom : RatFunc SampleDomain →+ RatFunc SampleDomain where
  toFun := CyclicIsogenyBounds.ratFuncDerivative
  map_zero' := ratFuncDerivative_zero
  map_add' := ratFuncDerivative_add

theorem eval_of_mul_eq {L : Type} [Field L] (φ : SampleDomain →+* L) (s : L) (r : RatFunc SampleDomain) (p q : SampleDomain[X])
    (hr : r * alg q = alg p) (hs : q.eval₂ φ s ≠ 0) :
    RatFunc.eval φ s r = p.eval₂ φ s / q.eval₂ φ s := by
  have hq : q ≠ 0 := by rintro rfl; simp at hs
  have hr' : r = alg p / alg q := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq)]; exact hr
  have hdvd : r.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, hr'⟩
  have hds : r.denom.eval₂ φ s ≠ 0 := fun h0 =>
    hs (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ s hdvd h0)
  have h1 : r.num * q = p * r.denom := by rw [hr']; exact num_mul_eq_mul_denom p q hq
  unfold RatFunc.eval
  rw [div_eq_div_iff hds hs, ← eval₂_mul, ← eval₂_mul, h1]

end HasBoundedAnnihilatingPolynomial

section AffineAddition

variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain]

local notation "alg" => algebraMap SampleDomain[X] (RatFunc SampleDomain)
local notation "ratFuncScalarMap" => algebraMap SampleDomain (RatFunc SampleDomain)

variable (l : SampleDomain) (C : AddSubgroup (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point) [Finite C]

theorem nonzeroPoints_finite2 : (CyclicIsogenyBounds.nonzeroSubgroupPoints l C).Finite := (Set.toFinite (C : Set (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point)).sdiff

def nonzeroPointFinset : Finset (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point := (nonzeroPoints_finite2 l C).toFinset

theorem mem_nonzeroFinset {T : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point} : T ∈ nonzeroPointFinset l C ↔ T ∈ CyclicIsogenyBounds.nonzeroSubgroupPoints l C := by
  simp [nonzeroPointFinset]

theorem polynomial_eq_prod : CyclicIsogenyBounds.subgroupXProduct l C = ∏ T ∈ nonzeroPointFinset l C, (X - Polynomial.C (CyclicIsogenyBounds.pointX2 T)) := by
  unfold CyclicIsogenyBounds.subgroupXProduct nonzeroPointFinset
  exact finprod_mem_eq_finite_toFinset_prod _ (nonzeroPoints_finite2 l C)

theorem kernelPoly_ne_zero : CyclicIsogenyBounds.subgroupXProduct l C ≠ 0 := by
  rw [polynomial_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun T _ => X_sub_C_ne_zero _

theorem eval2_kernelPoly {L : Type} [Field L] (φ : SampleDomain →+* L) (s : L) :
    (CyclicIsogenyBounds.subgroupXProduct l C).eval₂ φ s = ∏ T ∈ nonzeroPointFinset l C, (s - φ (CyclicIsogenyBounds.pointX2 T)) := by
  rw [polynomial_eq_prod, eval₂_finsetProd]
  simp

def term (T : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point) : RatFunc SampleDomain :=
  ratFuncScalarMap ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) / (RatFunc.X - ratFuncScalarMap (CyclicIsogenyBounds.pointX2 T)) +
    2 * ratFuncScalarMap ((CyclicIsogenyBounds.f l).eval (CyclicIsogenyBounds.pointX2 T)) / (RatFunc.X - ratFuncScalarMap (CyclicIsogenyBounds.pointX2 T)) ^ 2

theorem translationSum_eq_finset_sum : CyclicIsogenyBounds.V.translationSum l C = RatFunc.X + ∑ T ∈ nonzeroPointFinset l C, term l T := by
  unfold CyclicIsogenyBounds.V.translationSum nonzeroPointFinset
  rw [finsum_mem_eq_finite_toFinset_sum _ (nonzeroPoints_finite2 l C)]
  rfl

theorem X_sub_const_eq_algebraMap (c : SampleDomain) : RatFunc.X - ratFuncScalarMap c = alg (X - Polynomial.C c) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem X_sub_const_ne_zero (c : SampleDomain) : RatFunc.X - ratFuncScalarMap c ≠ 0 := by
  rw [X_sub_const_eq_algebraMap]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)

theorem ratFuncDerivative_term (a b c : SampleDomain) :
    CyclicIsogenyBounds.ratFuncDerivative (ratFuncScalarMap a / (RatFunc.X - ratFuncScalarMap c) + 2 * ratFuncScalarMap b / (RatFunc.X - ratFuncScalarMap c) ^ 2) =
      -(ratFuncScalarMap a / (RatFunc.X - ratFuncScalarMap c) ^ 2 + 4 * ratFuncScalarMap b / (RatFunc.X - ratFuncScalarMap c) ^ 3) := by
  have hq : (X - Polynomial.C c) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h0 : RatFunc.X - RatFunc.C c ≠ 0 := by
    have := X_sub_const_ne_zero (SampleDomain := SampleDomain) c; simpa using this
  have e : ratFuncScalarMap a / (RatFunc.X - ratFuncScalarMap c) + 2 * ratFuncScalarMap b / (RatFunc.X - ratFuncScalarMap c) ^ 2 =
      alg (Polynomial.C a * (X - Polynomial.C c) + 2 * Polynomial.C b) /
        alg ((X - Polynomial.C c) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    field_simp
  rw [e, ratFuncDerivative_div2 _ _ hq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_pow, derivative_ofNat, map_zero, map_one, map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  field_simp
  ring

theorem ratFuncDerivative_shiftedX : CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.translationSum l C) = 1 - ∑ T ∈ nonzeroPointFinset l C,
    (ratFuncScalarMap ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) / (RatFunc.X - ratFuncScalarMap (CyclicIsogenyBounds.pointX2 T)) ^ 2 +
      4 * ratFuncScalarMap ((CyclicIsogenyBounds.f l).eval (CyclicIsogenyBounds.pointX2 T)) / (RatFunc.X - ratFuncScalarMap (CyclicIsogenyBounds.pointX2 T)) ^ 3) := by
  have h := map_sum (ratFuncDerivativeHom (SampleDomain := SampleDomain)) (term l) (nonzeroPointFinset l C)
  have hX : CyclicIsogenyBounds.ratFuncDerivative (RatFunc.X : RatFunc SampleDomain) = 1 := by
    rw [← RatFunc.algebraMap_X, CyclicIsogenyBounds.rat_func_derivative_algebraMap]; simp
  rw [translationSum_eq_finset_sum, ratFuncDerivative_add, hX]
  change 1 + ratFuncDerivativeHom (∑ T ∈ nonzeroPointFinset l C, term l T) = _
  rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  exact ratFuncDerivative_term _ _ _

theorem shiftedX_mul_kernelSq_poly : ∃ N : SampleDomain[X], CyclicIsogenyBounds.V.translationSum l C * alg (CyclicIsogenyBounds.subgroupXProduct l C ^ 2) = alg N := by
  rw [translationSum_eq_finset_sum, add_mul]
  have hsum : ∃ p : SampleDomain[X], (∑ T ∈ nonzeroPointFinset l C, term l T) * alg (CyclicIsogenyBounds.subgroupXProduct l C ^ 2) = alg p := by
    refine Finset.sum_induction _ (fun r => ∃ p : SampleDomain[X], r * alg (CyclicIsogenyBounds.subgroupXProduct l C ^ 2) = alg p)
      ?_ ?_ ?_
    · rintro r1 r2 ⟨p1, h1⟩ ⟨p2, h2⟩
      exact ⟨p1 + p2, by rw [add_mul, h1, h2, map_add]⟩
    · exact ⟨0, by simp⟩
    · intro T hT
      obtain ⟨q, hq⟩ : (X - Polynomial.C (CyclicIsogenyBounds.pointX2 T)) ∣ CyclicIsogenyBounds.subgroupXProduct l C := by
        rw [polynomial_eq_prod]; exact Finset.dvd_prod_of_mem _ hT
      refine ⟨Polynomial.C ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) * (X - Polynomial.C (CyclicIsogenyBounds.pointX2 T)) * q ^ 2
        + 2 * Polynomial.C ((CyclicIsogenyBounds.f l).eval (CyclicIsogenyBounds.pointX2 T)) * q ^ 2, ?_⟩
      have h0 : RatFunc.X - RatFunc.C (CyclicIsogenyBounds.pointX2 T) ≠ 0 := by
        have := X_sub_const_ne_zero (SampleDomain := SampleDomain) (CyclicIsogenyBounds.pointX2 T); simpa using this
      rw [hq, term]
      simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      field_simp
  obtain ⟨p, hp⟩ := hsum
  refine ⟨X * CyclicIsogenyBounds.subgroupXProduct l C ^ 2 + p, ?_⟩
  rw [hp, map_add, map_mul, RatFunc.algebraMap_X]

def curveEquationDefect : RatFunc SampleDomain :=
  alg (CyclicIsogenyBounds.f l) * CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.translationSum l C) ^ 2 - aeval (CyclicIsogenyBounds.V.translationSum l C) (CyclicIsogenyBounds.g l C)

theorem eval2_isogenyCubic {L : Type} [Field L] (φ : SampleDomain →+* L) (z : L) :
    (CyclicIsogenyBounds.g l C).eval₂ φ z = z ^ 3 + φ (CyclicIsogenyBounds.legendreA2Coeff l) * z ^ 2 + φ (l - 5 * CyclicIsogenyBounds.subgroupDerivativeSum l C) * z +
      φ (-4 * CyclicIsogenyBounds.legendreA2Coeff l * CyclicIsogenyBounds.subgroupDerivativeSum l C - 7 * CyclicIsogenyBounds.subgroupCubicMoment l C) := by
  simp [CyclicIsogenyBounds.g]

theorem aeval_isogenyCubic (z : RatFunc SampleDomain) :
    aeval z (CyclicIsogenyBounds.g l C) = z ^ 3 + ratFuncScalarMap (CyclicIsogenyBounds.legendreA2Coeff l) * z ^ 2 + ratFuncScalarMap (l - 5 * CyclicIsogenyBounds.subgroupDerivativeSum l C) * z +
      ratFuncScalarMap (-4 * CyclicIsogenyBounds.legendreA2Coeff l * CyclicIsogenyBounds.subgroupDerivativeSum l C - 7 * CyclicIsogenyBounds.subgroupCubicMoment l C) := by
  simp [CyclicIsogenyBounds.g]

def wronskian4 (N E : SampleDomain[X]) : SampleDomain[X] := derivative N * E - N * derivative E

def residualNumerator (N E : SampleDomain[X]) : SampleDomain[X] :=
  CyclicIsogenyBounds.f l * wronskian4 N E ^ 2 -
    (N ^ 3 + Polynomial.C (CyclicIsogenyBounds.legendreA2Coeff l) * N ^ 2 * E + Polynomial.C (l - 5 * CyclicIsogenyBounds.subgroupDerivativeSum l C) * N * E ^ 2 +
      Polynomial.C (-4 * CyclicIsogenyBounds.legendreA2Coeff l * CyclicIsogenyBounds.subgroupDerivativeSum l C - 7 * CyclicIsogenyBounds.subgroupCubicMoment l C) * E ^ 3) * E

theorem exists_finite_coset_reps : ∃ N : SampleDomain[X],
    CyclicIsogenyBounds.V.translationSum l C * alg (CyclicIsogenyBounds.subgroupXProduct l C ^ 2) = alg N ∧
    CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.translationSum l C) * alg ((CyclicIsogenyBounds.subgroupXProduct l C ^ 2) ^ 2) = alg (wronskian4 N (CyclicIsogenyBounds.subgroupXProduct l C ^ 2)) ∧
    curveEquationDefect l C * alg ((CyclicIsogenyBounds.subgroupXProduct l C ^ 2) ^ 4) = alg (residualNumerator l C N (CyclicIsogenyBounds.subgroupXProduct l C ^ 2)) := by
  obtain ⟨N, hN⟩ := shiftedX_mul_kernelSq_poly l C
  have hSqNe : CyclicIsogenyBounds.subgroupXProduct l C ^ 2 ≠ 0 := pow_ne_zero _ (kernelPoly_ne_zero l C)
  generalize CyclicIsogenyBounds.subgroupXProduct l C ^ 2 = E at hN hSqNe ⊢
  have hAlgENeZero : alg E ≠ 0 := RatFunc.algebraMap_ne_zero hSqNe
  have hX : CyclicIsogenyBounds.V.translationSum l C = alg N / alg E := by rw [eq_div_iff hAlgENeZero]; exact hN
  have hXCoordEq : CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.translationSum l C) = alg (wronskian4 N E) / (alg E) ^ 2 := by
    rw [hX, ratFuncDerivative_div2 _ _ hSqNe]; rfl
  refine ⟨N, hN, ?_, ?_⟩
  · rw [hXCoordEq, (algebraMap SampleDomain[X] (RatFunc SampleDomain)).map_pow]; field_simp
  · rw [curveEquationDefect, aeval_isogenyCubic, hXCoordEq, hX, residualNumerator]
    simp only [RingHom.map_pow, RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
    field_simp

theorem eval_cubicResidual {L : Type} [Field L] (φ : SampleDomain →+* L) (s : L) (hs : (CyclicIsogenyBounds.subgroupXProduct l C).eval₂ φ s ≠ 0) :
    RatFunc.eval φ s (curveEquationDefect l C) = (CyclicIsogenyBounds.f l).eval₂ φ s * (RatFunc.eval φ s (CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.translationSum l C))) ^ 2 -
      (CyclicIsogenyBounds.g l C).eval₂ φ (RatFunc.eval φ s (CyclicIsogenyBounds.V.translationSum l C)) := by
  obtain ⟨N, hN, hN2, hA⟩ := exists_finite_coset_reps l C
  have hE : (CyclicIsogenyBounds.subgroupXProduct l C ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hs
  have hEvalSquareNeZero : ((CyclicIsogenyBounds.subgroupXProduct l C ^ 2) ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  have hPowNeZero3 : ((CyclicIsogenyBounds.subgroupXProduct l C ^ 2) ^ 4).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  rw [eval_of_mul_eq φ s _ _ _ hN hE, eval_of_mul_eq φ s _ _ _ hN2 hEvalSquareNeZero, eval_of_mul_eq φ s _ _ _ hA hPowNeZero3, eval2_isogenyCubic]
  generalize CyclicIsogenyBounds.subgroupXProduct l C ^ 2 = E at hE hEvalSquareNeZero hPowNeZero3 ⊢
  simp only [residualNumerator, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C] at hEvalSquareNeZero hPowNeZero3 ⊢
  field_simp

end AffineAddition


section Val

variable {SampleDomain : Type} [Field SampleDomain] {L : Type} [Field L] [Algebra SampleDomain L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap SampleDomain L

theorem valuation_const_le_one3 (hw : ∀ c : SampleDomain, c ≠ 0 → w (am c) = 1) (c : SampleDomain) : w (am c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem mul_lt_one' {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem pow_bound_le_counting_bound (hw : ∀ c : SampleDomain, c ≠ 0 → w (am c) = 1) (p : SampleDomain[X]) {a : L} (ha : w a ≤ 1) :
    w (p.eval₂ am a) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (valuation_const_le_one3 w hw _) (pow_le_one' ha i)

theorem biquadratic_eval_difference_bounds (hw : ∀ c : SampleDomain, c ≠ 0 → w (am c) = 1) (p : SampleDomain[X]) {a b : L} (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hab : w (a - b) < 1) : w (p.eval₂ am a - p.eval₂ am b) < 1 := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_one' (valuation_const_le_one3 w hw _) (mul_lt_one' ?_ hab)
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

theorem one_lt_valuation_inv2 {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0) : 1 < w ε⁻¹ := by
  by_contra h
  rw [not_lt] at h
  have : w ε⁻¹ * w ε < 1 := mul_lt_one' h hε
  rw [← map_mul, inv_mul_cancel₀ hε0, map_one] at this
  exact lt_irrefl _ this

theorem one_le_abv_eval_inv (hw : ∀ c : SampleDomain, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    (p : SampleDomain[X]) (hp : p ≠ 0) : 1 ≤ w (p.eval₂ am ε⁻¹) := by
  let _ : Invertible ε⁻¹ := invertibleOfNonzero (inv_ne_zero hε0)
  have h1 := eval₂_reverse_mul_pow am ε⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h1
  have hlc : w (am p.leadingCoeff) = 1 := hw _ (leadingCoeff_ne_zero.mpr hp)
  have h2 : w (p.reverse.eval₂ am ε) = 1 := by
    have hd := biquadratic_eval_difference_bounds w hw p.reverse (a := ε) (b := 0) hε.le (by simp) (by simpa using hε)
    rw [eval₂_at_zero, coeff_zero_reverse] at hd
    rw [Valuation.map_eq_of_sub_lt w (by rw [hlc]; exact hd), hlc]
  rw [← h1, map_mul, h2, one_mul, map_pow]
  exact one_le_pow₀ (one_lt_valuation_inv2 w hε hε0).le

theorem exists_valuationSubring_X_lt_one {M : Type} [Field M] (ι : RatFunc SampleDomain →+* M) :
    ∃ V : ValuationSubring M, (∀ c : SampleDomain, c ≠ 0 → V.valuation (ι (algebraMap SampleDomain (RatFunc SampleDomain) c)) = 1) ∧
      V.valuation (ι RatFunc.X) < 1 := by
  classical
  set v0 := (Polynomial.idealX SampleDomain).valuation (RatFunc SampleDomain) with hNz2
  set valuationRing := v0.valuationSubring
  have hmem : ∀ p : SampleDomain[X], algebraMap SampleDomain[X] (RatFunc SampleDomain) p ∈ valuationRing := fun p => by
    rw [Valuation.mem_valuationSubring_iff]
    exact (Polynomial.idealX SampleDomain).valuation_le_one p
  have hX : v0 RatFunc.X < 1 := by
    rw [← RatFunc.algebraMap_X, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let restrictedMap : valuationRing →+* M := ι.comp valuationRing.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing restrictedMap
  refine ⟨V, fun c hc => ?_, ?_⟩
  · have h1 : ∀ c : SampleDomain, V.valuation (ι (algebraMap SampleDomain (RatFunc SampleDomain) c)) ≤ 1 := fun c => by
      rw [ValuationSubring.valuation_le_one_iff]
      have := hV ⟨_, hmem (Polynomial.C c)⟩
      simpa [restrictedMap, RatFunc.algebraMap_C] using this
    have h2 := h1 c⁻¹
    have h3 : V.valuation (ι (algebraMap SampleDomain (RatFunc SampleDomain) c)) *
        V.valuation (ι (algebraMap SampleDomain (RatFunc SampleDomain) c⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
    by_contra hNonzero
    have : V.valuation (ι (algebraMap SampleDomain (RatFunc SampleDomain) c)) < 1 := lt_of_le_of_ne (h1 c) hNonzero
    have h4 := mul_lt_one' h2 this
    rw [mul_comm, h3] at h4
    exact lt_irrefl _ h4
  · have hXm : algebraMap SampleDomain[X] (RatFunc SampleDomain) Polynomial.X ∈ valuationRing := hmem _
    set x0 : valuationRing := ⟨_, hXm⟩
    have hNotUnit4 : ¬ IsUnit x0 := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : (RatFunc.X : RatFunc SampleDomain) * (b : RatFunc SampleDomain) = 1 := by
        have := congrArg Subtype.val hb; simpa [x0, RatFunc.algebraMap_X] using this
      have hbv : v0 b ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp b.2
      have h5 := mul_lt_one' hbv hX
      rw [mul_comm, ← map_mul, hb', map_one] at h5
      exact lt_irrefl _ h5
    have hImageNonunit : ¬ IsUnit (restrictedMap.codRestrict V.toSubring hV x0) := fun h => hNotUnit4 (hloc.map_nonunit _ h)
    have hValImageLtOne := (V.valuation_lt_one_iff (restrictedMap.codRestrict V.toSubring hV x0)).mp hImageNonunit
    simpa [restrictedMap, x0, RatFunc.algebraMap_X] using hValImageLtOne

end Val

section SpanCoordinates

variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] {L : Type} [Field L] [Algebra SampleDomain L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap SampleDomain L

theorem mem_integer (hw : ∀ c : SampleDomain, c ≠ 0 → w (am c) = 1) (c : SampleDomain) : am c ∈ w.integer :=
  valuation_const_le_one3 w hw c

theorem inv_sub_eq_mul_inv {ε c : L} (hε0 : ε ≠ 0) (hc : 1 - c * ε ≠ 0) :
    (ε⁻¹ - c)⁻¹ = ε * (1 - c * ε)⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm c ε] at hc
  field_simp

theorem valuation_one_sub_mul_eq_one {ε c : L} (hε : w ε < 1) (hc : w c ≤ 1) : w (1 - c * ε) = 1 :=
  Valuation.map_one_sub_of_lt w (by rw [map_mul]; exact mul_lt_one' hc hε)

theorem valuation_addX_sub_lt_one (hw : ∀ c : SampleDomain, c ≠ 0 → w (am c) = 1) (l : SampleDomain) {ε : L} (hε : w ε < 1)
    (hε0 : ε ≠ 0) {c d η exists_cusp_expansion : L} (hc : w c ≤ 1) (hd : w d ≤ 1)
    (hη : η ^ 2 = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l)) (hDistLe5 : d ^ 2 = c * (c - 1) * (c - am l))
    (hxp : exists_cusp_expansion = ((η - d) / (ε⁻¹ - c)) ^ 2 - am (CyclicIsogenyBounds.legendreA2Coeff l) - ε⁻¹ - c) : w (exists_cusp_expansion - c) < 1 := by
  have hu1 := valuation_one_sub_mul_eq_one w hε hc
  have hu0 : 1 - c * ε ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set t := (ε⁻¹ - c)⁻¹ with ht
  have hs0 : ε⁻¹ - c ≠ 0 := by
    intro h; apply hu0
    have h' : c = ε⁻¹ := by linear_combination -h
    rw [h', inv_mul_cancel₀ hε0, sub_self]
  have hInvSubMulT : (ε⁻¹ - c) * t = 1 := mul_inv_cancel₀ hs0
  have htv : w t < 1 := by
    rw [ht, inv_sub_eq_mul_inv hε0 hu0, map_mul, map_inv₀, hu1, inv_one, mul_one]; exact hε
  have hl : w (am l) ≤ 1 := valuation_const_le_one3 w hw l
  have hMapNegOneAdd : am (CyclicIsogenyBounds.legendreA2Coeff l) = -(1 + am l) := by simp [CyclicIsogenyBounds.legendreA2Coeff]
  set A' := 3 * c ^ 2 - 2 * (1 + am l) * c + am l
  set B' := c * (c - 1) * (c - am l)
  have hA' : w A' ≤ 1 := by
    have : A' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have hB' : w B' ≤ 1 := by
    have : B' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have key : exists_cusp_expansion - c = A' * t + 2 * B' * t ^ 2 - 2 * d * (η * t ^ 2) := by
    rw [hxp, div_eq_mul_inv, ← ht, hMapNegOneAdd]
    linear_combination t ^ 2 * hη + t ^ 2 * hDistLe5 +
      ((ε⁻¹ - c) * ((ε⁻¹ - c) * t + 1) + (3 * c - (1 + am l)) * ((ε⁻¹ - c) * t + 1) + A' * t) * hInvSubMulT
  have hsq : (η * t ^ 2) ^ 2 = t + (3 * c - (1 + am l)) * t ^ 2 + A' * t ^ 3 + B' * t ^ 4 := by
    rw [mul_pow, hη]
    linear_combination (t * (((ε⁻¹ - c) * t) ^ 2 + (ε⁻¹ - c) * t + 1) +
      (3 * c - (1 + am l)) * t ^ 2 * ((ε⁻¹ - c) * t + 1) + A' * t ^ 3) * hInvSubMulT
  have hValTSqLtOne : w (t ^ 2) < 1 := by rw [pow_two, map_mul]; exact mul_lt_one' htv.le htv
  have hValTCubeLtOne : w (t ^ 3) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' hValTSqLtOne.le htv
  have hValTFourthLtOne : w (t ^ 4) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' hValTCubeLtOne.le htv
  have hValEtaTSqLtOne : w (η * t ^ 2) < 1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 1 ≤ w ((η * t ^ 2) ^ 2) := by rw [map_pow]; exact one_le_pow₀ h
    have h2 : w ((η * t ^ 2) ^ 2) < 1 := by
      rw [hsq]
      refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w htv ?_) ?_) ?_
      · rw [map_mul]; exact mul_lt_one' (by
          have : 3 * c - (1 + am l) ∈ w.integer := by
            apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.one_mem, ofNat_mem]
          exact this) hValTSqLtOne
      · rw [map_mul]; exact mul_lt_one' hA' hValTCubeLtOne
      · rw [map_mul]; exact mul_lt_one' hB' hValTFourthLtOne
    exact absurd h1 (not_le.mpr h2)
  have h2B : w (2 * B') ≤ 1 := by
    have : 2 * B' ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hB'
    exact this
  have hValTwoMulDLeOne : w (2 * d) ≤ 1 := by
    have : 2 * d ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hd
    exact this
  rw [key]
  refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (Valuation.map_add_lt w ?_ ?_) ?_)
  · rw [map_mul]; exact mul_lt_one' hA' htv
  · rw [map_mul]; exact mul_lt_one' h2B hValTSqLtOne
  · rw [map_mul]; exact mul_lt_one' hValTwoMulDLeOne hValEtaTSqLtOne

end SpanCoordinates

theorem residual_expansion_identity {L : Type} [Field L] (e T1 hMulLe17 r1 r2 lL : L) (he : e ≠ 0) :
    e⁻¹ * (e⁻¹ - 1) * (e⁻¹ - lL) * (1 - (T1 * e ^ 2 + 2 * hMulLe17 * e ^ 3 + e ^ 4 * r2)) ^ 2 -
      ((e⁻¹ * (1 + T1 * e ^ 2 + hMulLe17 * e ^ 3 + e ^ 4 * r1)) ^ 3 +
        -(1 + lL) * (e⁻¹ * (1 + T1 * e ^ 2 + hMulLe17 * e ^ 3 + e ^ 4 * r1)) ^ 2 +
        (lL - 5 * T1) * (e⁻¹ * (1 + T1 * e ^ 2 + hMulLe17 * e ^ 3 + e ^ 4 * r1)) +
        (-4 * -(1 + lL) * T1 - 7 * hMulLe17)) = e * (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * hMulLe17 + r2 * e) + 2 * (1 + lL) * (hMulLe17 + r1 * e) -
        2 * lL * (T1 + 2 * hMulLe17 * e + r2 * e ^ 2) +
        (T1 + 2 * hMulLe17 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + hMulLe17 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + hMulLe17 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + hMulLe17 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + hMulLe17 * e + r1 * e ^ 2)) := by
  field_simp
  ring

theorem residual_coefficient_mem_subring {L : Type} [Field L] (S : Subring L) {e T1 hMulLe17 r1 r2 lL : L} (he : e ∈ S) (h1 : T1 ∈ S)
    (h2 : hMulLe17 ∈ S) (hr1 : r1 ∈ S) (hRSq3 : r2 ∈ S) (hl : lL ∈ S) : (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * hMulLe17 + r2 * e) + 2 * (1 + lL) * (hMulLe17 + r1 * e) -
        2 * lL * (T1 + 2 * hMulLe17 * e + r2 * e ^ 2) +
        (T1 + 2 * hMulLe17 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + hMulLe17 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + hMulLe17 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + hMulLe17 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + hMulLe17 * e + r1 * e ^ 2)) ∈ S := by
  have hTwoMem : (2 : L) ∈ S := ofNat_mem S 2
  have hThreeMem : (3 : L) ∈ S := ofNat_mem S 3
  have hFiveMem : (5 : L) ∈ S := ofNat_mem S 5
  have hp : T1 + hMulLe17 * e + r1 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem h2 he)) (S.mul_mem hr1 (S.pow_mem he 2))
  have hq : T1 + 2 * hMulLe17 * e + r2 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem (S.mul_mem hTwoMem h2) he)) (S.mul_mem hRSq3 (S.pow_mem he 2))
  have hNeZero33 : 1 + lL ∈ S := S.add_mem S.one_mem hl
  generalize T1 + hMulLe17 * e + r1 * e ^ 2 = p at hp ⊢
  generalize T1 + 2 * hMulLe17 * e + r2 * e ^ 2 = q at hq ⊢
  generalize 1 + lL = m at hNeZero33 ⊢
  apply_rules (maxDepth := 100) [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
    Subring.one_mem, Subring.neg_mem]

section EllipticReduction

variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] {L : Type} [Field L] [Algebra SampleDomain L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap SampleDomain L

variable (l : SampleDomain) (C : AddSubgroup (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point) [Finite C]

theorem sum_derivative_eval_eq : ∑ T ∈ nonzeroPointFinset l C, am ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) = am (CyclicIsogenyBounds.subgroupDerivativeSum l C) := by
  rw [CyclicIsogenyBounds.subgroupDerivativeSum, finsum_mem_eq_finite_toFinset_sum _ (nonzeroPoints_finite2 l C), map_sum]; rfl

theorem sum_weighted_eval_eq : ∑ T ∈ nonzeroPointFinset l C, (am (CyclicIsogenyBounds.pointX2 T) * am ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) +
    2 * am ((CyclicIsogenyBounds.f l).eval (CyclicIsogenyBounds.pointX2 T))) = am (CyclicIsogenyBounds.subgroupCubicMoment l C) := by
  rw [CyclicIsogenyBounds.subgroupCubicMoment, finsum_mem_eq_finite_toFinset_sum _ (nonzeroPoints_finite2 l C), map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem valuation_residual_eval_lt_one (hw : ∀ c : SampleDomain, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    {epsilonFactor evalValue : L}
    (hX : epsilonFactor = ε⁻¹ + ∑ T ∈ nonzeroPointFinset l C, (am ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) / (ε⁻¹ - am (CyclicIsogenyBounds.pointX2 T)) +
      2 * am ((CyclicIsogenyBounds.f l).eval (CyclicIsogenyBounds.pointX2 T)) / (ε⁻¹ - am (CyclicIsogenyBounds.pointX2 T)) ^ 2))
    (hXCoordEq : evalValue = 1 - ∑ T ∈ nonzeroPointFinset l C, (am ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) / (ε⁻¹ - am (CyclicIsogenyBounds.pointX2 T)) ^ 2 +
      4 * am ((CyclicIsogenyBounds.f l).eval (CyclicIsogenyBounds.pointX2 T)) / (ε⁻¹ - am (CyclicIsogenyBounds.pointX2 T)) ^ 3)) :
    w ((CyclicIsogenyBounds.f l).eval₂ am ε⁻¹ * evalValue ^ 2 - (CyclicIsogenyBounds.g l C).eval₂ am epsilonFactor) < 1 := by
  set A : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point → L := fun T => am ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) with hA
  set B : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point → L := fun T => am ((CyclicIsogenyBounds.f l).eval (CyclicIsogenyBounds.pointX2 T)) with hB
  set c : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point → L := fun T => am (CyclicIsogenyBounds.pointX2 T) with hc
  set u : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point → L := fun T => (1 - c T * ε)⁻¹ with hu
  have hCIntegral : ∀ T, c T ∈ w.integer := fun T => mem_integer w hw _
  have hAI : ∀ T, A T ∈ w.integer := fun T => mem_integer w hw _
  have hBI : ∀ T, B T ∈ w.integer := fun T => mem_integer w hw _
  have hu1 : ∀ T, w (1 - c T * ε) = 1 := fun T => valuation_one_sub_mul_eq_one w hε (hCIntegral T)
  have hu0 : ∀ T, 1 - c T * ε ≠ 0 := fun T h => by
    have := hu1 T; rw [h, map_zero] at this; exact zero_ne_one this
  have hUMulOneSub : ∀ T, u T * (1 - c T * ε) = 1 := fun T => inv_mul_cancel₀ (hu0 T)
  have hUIntegral : ∀ T, u T ∈ w.integer := fun T => by
    show w (u T) ≤ 1
    rw [hu, map_inv₀, hu1, inv_one]
  have hinv : ∀ T, (ε⁻¹ - c T)⁻¹ = ε * u T := fun T => inv_sub_eq_mul_inv hε0 (hu0 T)
  set r : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T + 2 * B T * c T * u T * (1 + u T) with hr
  set q : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T * (u T + 2) + 4 * B T * c T * u T * (u T ^ 2 + u T + 1) with hq
  have sigma_coordinates : ∀ T, ε * (A T / (ε⁻¹ - c T) + 2 * B T / (ε⁻¹ - c T) ^ 2) =
      A T * ε ^ 2 + (c T * A T + 2 * B T) * ε ^ 3 + ε ^ 4 * r T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (1 + c T * ε) + 2 * B T * ε ^ 3 * (u T + 1)) * hUMulOneSub T
  have paired_orbit_defined_by_linear_forms : ∀ T, A T / (ε⁻¹ - c T) ^ 2 + 4 * B T / (ε⁻¹ - c T) ^ 3 =
      A T * ε ^ 2 + (2 * (c T * A T + 2 * B T)) * ε ^ 3 + ε ^ 4 * q T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (u T * (1 + c T * ε) + 1 + 2 * c T * ε) +
      4 * B T * ε ^ 3 * (u T ^ 2 + u T + 1)) * hUMulOneSub T
  set sumR := ∑ T ∈ nonzeroPointFinset l C, r T
  set sumQ := ∑ T ∈ nonzeroPointFinset l C, q T
  have hSumRIntegral : sumR ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show r T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, hCIntegral, hUIntegral]
  have hSumQIntegral : sumQ ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show q T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, hCIntegral, hUIntegral]
  have e1 : ∑ T ∈ nonzeroPointFinset l C, A T = am (CyclicIsogenyBounds.subgroupDerivativeSum l C) := sum_derivative_eval_eq l C
  have e2 : ∑ T ∈ nonzeroPointFinset l C, (c T * A T + 2 * B T) = am (CyclicIsogenyBounds.subgroupCubicMoment l C) := sum_weighted_eval_eq l C
  have hEpsilonExpansion : epsilonFactor = ε⁻¹ * (1 + am (CyclicIsogenyBounds.subgroupDerivativeSum l C) * ε ^ 2 + am (CyclicIsogenyBounds.subgroupCubicMoment l C) * ε ^ 3 + ε ^ 4 * sumR) := by
    have h1 : ε * epsilonFactor = 1 + am (CyclicIsogenyBounds.subgroupDerivativeSum l C) * ε ^ 2 + am (CyclicIsogenyBounds.subgroupCubicMoment l C) * ε ^ 3 + ε ^ 4 * sumR := by
      rw [hX, mul_add, mul_inv_cancel₀ hε0, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun T _ => sigma_coordinates T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, e1, e2]
      ring
    rw [← h1]; field_simp
  have hValEval : evalValue = 1 - (am (CyclicIsogenyBounds.subgroupDerivativeSum l C) * ε ^ 2 + 2 * am (CyclicIsogenyBounds.subgroupCubicMoment l C) * ε ^ 3 + ε ^ 4 * sumQ) := by
    rw [hXCoordEq, Finset.sum_congr rfl fun T _ => paired_orbit_defined_by_linear_forms T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
  have hf : (CyclicIsogenyBounds.f l).eval₂ am ε⁻¹ = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l) := by simp [CyclicIsogenyBounds.f]
  have h2 : am (CyclicIsogenyBounds.legendreA2Coeff l) = -(1 + am l) := by simp [CyclicIsogenyBounds.legendreA2Coeff]
  have h3 : am (l - 5 * CyclicIsogenyBounds.subgroupDerivativeSum l C) = am l - 5 * am (CyclicIsogenyBounds.subgroupDerivativeSum l C) := by
    simp only [map_sub, map_mul, map_ofNat]
  have h4 : am (-4 * CyclicIsogenyBounds.legendreA2Coeff l * CyclicIsogenyBounds.subgroupDerivativeSum l C - 7 * CyclicIsogenyBounds.subgroupCubicMoment l C) =
      -4 * -(1 + am l) * am (CyclicIsogenyBounds.subgroupDerivativeSum l C) - 7 * am (CyclicIsogenyBounds.subgroupCubicMoment l C) := by
    simp only [map_sub, map_mul, map_neg, map_add, map_one, map_ofNat, CyclicIsogenyBounds.legendreA2Coeff]
  rw [eval2_isogenyCubic, hf, h2, h3, h4, hEpsilonExpansion, hValEval, residual_expansion_identity _ _ _ _ _ _ hε0, map_mul, mul_comm]
  refine mul_lt_one' ?_ hε
  have hQuadraticCoeffIntegral : am (CyclicIsogenyBounds.subgroupDerivativeSum l C) ∈ w.integer := mem_integer w hw _
  have hCubicCoeffIntegral : am (CyclicIsogenyBounds.subgroupCubicMoment l C) ∈ w.integer := mem_integer w hw _
  have hMapLIntegral : am l ∈ w.integer := mem_integer w hw _
  have hEpsilonIntegral : ε ∈ w.integer := hε.le
  generalize am (CyclicIsogenyBounds.subgroupDerivativeSum l C) = T1 at hQuadraticCoeffIntegral ⊢
  generalize am (CyclicIsogenyBounds.subgroupCubicMoment l C) = hMulLe17 at hCubicCoeffIntegral ⊢
  generalize am l = lL at hMapLIntegral ⊢
  generalize sumR = r1 at hSumRIntegral ⊢
  generalize sumQ = r2 at hSumQIntegral ⊢
  generalize ε = e at hEpsilonIntegral ⊢
  exact residual_coefficient_mem_subring w.integer hEpsilonIntegral hQuadraticCoeffIntegral hCubicCoeffIntegral hSumRIntegral hSumQIntegral hMapLIntegral

end EllipticReduction


section Main

variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain]

open WeierstrassCurve WeierstrassCurve.Affine

theorem baseChange_some (l : SampleDomain) (L : Type) [Field L] [Algebra SampleDomain L] [DecidableEq L] {x y : SampleDomain}
    (h : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Nonsingular x y) :
    ∃ h', CyclicIsogenyBounds.V.quarterMin l L (Point.some x y h) = Point.some (algebraMap SampleDomain L x) (algebraMap SampleDomain L y) h' :=
  ⟨_, rfl⟩

theorem baseChange_equation_iff (l : SampleDomain) {L : Type} [Field L] [Algebra SampleDomain L] (x y : L) :
    ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).Equation x y ↔ y ^ 2 = (CyclicIsogenyBounds.f l).eval₂ (algebraMap SampleDomain L) x := by
  rw [equation_iff]
  simp only [CyclicIsogenyBounds.legendreCurveAt, CyclicIsogenyBounds.legendreA2Coeff, CyclicIsogenyBounds.f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, map_zero, map_neg, map_add, map_one]
  constructor <;> intro h <;> linear_combination h

theorem cubicResidual_eq_zero (hModelSmooth : CyclicIsogenyBounds.V.SubgroupTranslationInvariance) (l : SampleDomain) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1)
    (C : AddSubgroup (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point) [Finite C] : curveEquationDefect l C = 0 := by
  classical
  let L := AlgebraicClosure (RatFunc SampleDomain)
  obtain ⟨V, hVc, hValuationSpec⟩ := exists_valuationSubring_X_lt_one (algebraMap (RatFunc SampleDomain) L)
  set w := V.valuation
  have hw : ∀ c : SampleDomain, c ≠ 0 → w (algebraMap SampleDomain L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply SampleDomain (RatFunc SampleDomain) L]; exact hVc c hc
  set ε : L := algebraMap (RatFunc SampleDomain) L RatFunc.X with hEpsDef
  have hε : w ε < 1 := hValuationSpec
  have hε0 : ε ≠ 0 := by
    rw [hEpsDef]; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have hValInvGt : 1 < w ε⁻¹ := one_lt_valuation_inv2 w hε hε0
  have hInvNeConstant : ∀ c : SampleDomain, ε⁻¹ ≠ algebraMap SampleDomain L c := fun c h => by
    have := valuation_const_le_one3 w hw c; rw [← h] at this; exact absurd hValInvGt (not_lt.mpr this)
  have hinj : ∀ p : SampleDomain[X], p ≠ 0 → p.eval₂ (algebraMap SampleDomain L) ε⁻¹ ≠ 0 := fun p hp h => by
    have := one_le_abv_eval_inv w hw hε hε0 p hp
    rw [h, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  have hφ : nonZeroDivisors SampleDomain[X] ≤ (nonZeroDivisors L).comap (Polynomial.aeval ε⁻¹ : SampleDomain[X] →ₐ[SampleDomain] L) := fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, aeval_def]
    exact hinj p (nonZeroDivisors.ne_zero hp)
  set φ := RatFunc.liftAlgHom (Polynomial.aeval ε⁻¹ : SampleDomain[X] →ₐ[SampleDomain] L) hφ
  have hEvalEqPhi : ∀ r, RatFunc.eval (algebraMap SampleDomain L) ε⁻¹ r = φ r := fun r => by
    rw [RatFunc.liftAlgHom_apply, RatFunc.eval, aeval_def, aeval_def]
  have hPhiX : φ RatFunc.X = ε⁻¹ := by rw [← hEvalEqPhi, RatFunc.eval_X]
  have hφc : ∀ c, φ (algebraMap SampleDomain (RatFunc SampleDomain) c) = algebraMap SampleDomain L c := fun c => φ.commutes c
  have hEvalSumExpansion : RatFunc.eval (algebraMap SampleDomain L) ε⁻¹ (CyclicIsogenyBounds.V.translationSum l C) = ε⁻¹ + ∑ T ∈ nonzeroPointFinset l C,
      (algebraMap SampleDomain L ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) / (ε⁻¹ - algebraMap SampleDomain L (CyclicIsogenyBounds.pointX2 T)) +
        2 * algebraMap SampleDomain L ((CyclicIsogenyBounds.f l).eval (CyclicIsogenyBounds.pointX2 T)) / (ε⁻¹ - algebraMap SampleDomain L (CyclicIsogenyBounds.pointX2 T)) ^ 2) := by
    rw [hEvalEqPhi, translationSum_eq_finset_sum, map_add, map_sum, hPhiX]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [term, map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, hPhiX, hφc]
  have hEvalRatFunc : RatFunc.eval (algebraMap SampleDomain L) ε⁻¹ (CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.translationSum l C)) = 1 - ∑ T ∈ nonzeroPointFinset l C,
      (algebraMap SampleDomain L ((derivative (CyclicIsogenyBounds.f l)).eval (CyclicIsogenyBounds.pointX2 T)) / (ε⁻¹ - algebraMap SampleDomain L (CyclicIsogenyBounds.pointX2 T)) ^ 2 +
        4 * algebraMap SampleDomain L ((CyclicIsogenyBounds.f l).eval (CyclicIsogenyBounds.pointX2 T)) / (ε⁻¹ - algebraMap SampleDomain L (CyclicIsogenyBounds.pointX2 T)) ^ 3) := by
    rw [hEvalEqPhi, ratFuncDerivative_shiftedX, map_sub, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, hPhiX, hφc]
  have hEvalNeZero : (CyclicIsogenyBounds.subgroupXProduct l C).eval₂ (algebraMap SampleDomain L) ε⁻¹ ≠ 0 := hinj _ (kernelPoly_ne_zero l C)
  have hR : w (RatFunc.eval (algebraMap SampleDomain L) ε⁻¹ (curveEquationDefect l C)) < 1 := by
    rw [eval_cubicResidual l C _ _ hEvalNeZero]; exact valuation_residual_eval_lt_one w l C hw hε hε0 hEvalSumExpansion hEvalRatFunc
  have hTwoNeZero : (2 : L) ≠ 0 := by
    have := (algebraMap SampleDomain L).injective.ne (two_ne_zero (α := SampleDomain)); simpa using this
  have hEvalF : (CyclicIsogenyBounds.f l).eval₂ (algebraMap SampleDomain L) ε⁻¹ =
      ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - algebraMap SampleDomain L l) := by simp [CyclicIsogenyBounds.f]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((CyclicIsogenyBounds.f l).eval₂ (algebraMap SampleDomain L) ε⁻¹) two_pos
  rw [hEvalF] at hη
  have hEtaNeZero : η ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hη
    rcases mul_eq_zero.mp hη.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hInvNeConstant 0 (by rw [map_zero]; exact h)
      · exact hInvNeConstant 1 (by rw [map_one]; exact sub_eq_zero.mp h)
    · exact hInvNeConstant l (sub_eq_zero.mp h)
  have hS : ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).Nonsingular ε⁻¹ η := by
    rw [nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [baseChange_equation_iff, hη, hEvalF]
    · simp [CyclicIsogenyBounds.legendreCurveAt]
      intro h; apply hEtaNeZero
      first
        | exact h
        | exact (mul_eq_zero.mp (show (2 : L) * η = 0 by linear_combination h)).resolve_left hTwoNeZero
  let S : ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).Point := .some _ _ hS
  have hSC : ∀ T ∈ C, S ≠ CyclicIsogenyBounds.V.quarterMin l L T := by
    intro T _ h
    cases T with
    | zero =>
      have h0 : CyclicIsogenyBounds.V.quarterMin l L Point.zero = 0 := map_zero _
      rw [h0] at h
      have hS0 : (Point.some _ _ hS : ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).Point) ≠ 0 := fun h' => by cases h'
      exact hS0 h
    | some x y hT =>
      obtain ⟨h', e⟩ := baseChange_some l L hT
      rw [e] at h
      simp only [S, Point.some.injEq] at h
      exact hInvNeConstant x h.1
  have hPowNeZero3 : (CyclicIsogenyBounds.subgroupXProduct l C ^ 2) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (kernelPoly_ne_zero l C))
  have hDenomDvd : (curveEquationDefect l C).denom ∣ (CyclicIsogenyBounds.subgroupXProduct l C ^ 2) ^ 4 := by
    obtain ⟨N, -, -, hA⟩ := exists_finite_coset_reps l C
    refine (RatFunc.denom_dvd hPowNeZero3).mpr ⟨residualNumerator l C N (CyclicIsogenyBounds.subgroupXProduct l C ^ 2), ?_⟩
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hPowNeZero3)]; exact hA
  have hroots : ∀ T ∈ nonzeroPointFinset l C, (curveEquationDefect l C).num.eval (CyclicIsogenyBounds.pointX2 T) = 0 := by
    intro T hT
    obtain ⟨hTProperty, hTAux⟩ := (mem_nonzeroFinset l C).mp hT
    cases T with
    | zero => exact (hTAux rfl).elim
    | some x y hNonsingular4 =>
      show (curveEquationDefect l C).num.eval x = 0
      obtain ⟨hT'', hPointAux⟩ := baseChange_some l L hNonsingular4
      have hNonzero : ε⁻¹ ≠ algebraMap SampleDomain L x := hInvNeConstant x
      have hPointAddEq : S + CyclicIsogenyBounds.V.quarterMin l L (.some x y hNonsingular4) =
          .some _ _ (nonsingular_add hS hT'' (fun h => hNonzero h.1)) := by
        rw [hPointAux]; exact Point.add_of_X_ne hNonzero
      have hNonsingAdd := (baseChange_equation_iff l _ _).mp (nonsingular_add hS hT'' (fun h => hNonzero h.1)).1
      have hAddX2 : ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).addX ε⁻¹ (algebraMap SampleDomain L x)
          (((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).slope ε⁻¹ (algebraMap SampleDomain L x) η (algebraMap SampleDomain L y)) =
          ((η - algebraMap SampleDomain L y) / (ε⁻¹ - algebraMap SampleDomain L x)) ^ 2 -
          algebraMap SampleDomain L (CyclicIsogenyBounds.legendreA2Coeff l) - ε⁻¹ - algebraMap SampleDomain L x := by
        rw [slope_of_X_ne hNonzero]
        simp [CyclicIsogenyBounds.legendreCurveAt, WeierstrassCurve.baseChange]
      have hDistLe5 : algebraMap SampleDomain L y ^ 2 = algebraMap SampleDomain L x * (algebraMap SampleDomain L x - 1) *
          (algebraMap SampleDomain L x - algebraMap SampleDomain L l) := by
        rw [(baseChange_equation_iff l _ _).mp hT''.1]; simp [CyclicIsogenyBounds.f]
      have hxP : CyclicIsogenyBounds.pointX2 (S + CyclicIsogenyBounds.V.quarterMin l L (.some x y hNonsingular4)) = ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).addX ε⁻¹
          (algebraMap SampleDomain L x)
          (((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).slope ε⁻¹ (algebraMap SampleDomain L x) η (algebraMap SampleDomain L y)) := by
        rw [hPointAddEq]; rfl
      have hAddYEq : CyclicIsogenyBounds.V.hInvLogMulLe (S + CyclicIsogenyBounds.V.quarterMin l L (.some x y hNonsingular4)) = ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).addY ε⁻¹
          (algebraMap SampleDomain L x) η
          (((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).slope ε⁻¹ (algebraMap SampleDomain L x) η (algebraMap SampleDomain L y)) := by
        rw [hPointAddEq]; rfl
      set exists_cusp_expansion := ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).addX ε⁻¹ (algebraMap SampleDomain L x)
          (((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).slope ε⁻¹ (algebraMap SampleDomain L x) η (algebraMap SampleDomain L y)) with hSlopeDef
      set yp := ((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).addY ε⁻¹ (algebraMap SampleDomain L x) η
          (((CyclicIsogenyBounds.legendreCurveAt l).toAffine⁄L).slope ε⁻¹ (algebraMap SampleDomain L x) η (algebraMap SampleDomain L y)) with slopeVal
      have hPointEq := hNonsingAdd
      have hxp := hAddX2
      have hValuationEstimate := valuation_addX_sub_lt_one w hw l hε hε0 (valuation_const_le_one3 w hw x) (valuation_const_le_one3 w hw y) hη hDistLe5 hxp
      have hValLe3 : w exists_cusp_expansion ≤ 1 := by
        have : exists_cusp_expansion = algebraMap SampleDomain L x + (exists_cusp_expansion - algebraMap SampleDomain L x) := by ring
        rw [this]
        exact le_trans (Valuation.map_add w _ _) (max_le (valuation_const_le_one3 w hw x) hValuationEstimate.le)
      have hEvalNeZero12 : (CyclicIsogenyBounds.subgroupXProduct l C).eval₂ (algebraMap SampleDomain L) exists_cusp_expansion ≠ 0 := by
        rw [eval2_kernelPoly, Finset.prod_ne_zero_iff]
        intro T' hT' h0
        obtain ⟨hTPrime2, hTPrimeAux⟩ := (mem_nonzeroFinset l C).mp hT'
        cases T' with
        | zero => exact hTPrimeAux rfl
        | some x' y' h' =>
          obtain ⟨h'', hValSub⟩ := baseChange_some l L h'
          have hx' : exists_cusp_expansion = algebraMap SampleDomain L x' := sub_eq_zero.mp h0
          have hPointsEqOrNeg := (Point.X_eq_iff (h₁ := nonsingular_add hS hT'' (fun h => hNonzero h.1)) (h₂ := h'')).mp hx'
          rw [← hPointAddEq, ← hValSub] at hPointsEqOrNeg
          rcases hPointsEqOrNeg with h1 | h1
          · apply hSC (Point.some x' y' h' - Point.some x y hNonsingular4) (C.sub_mem hTPrime2 hTProperty)
            rw [map_sub, ← h1]; abel
          · apply hSC (-(Point.some x' y' h') - Point.some x y hNonsingular4) (C.sub_mem (C.neg_mem hTPrime2) hTProperty)
            rw [map_sub, map_neg, ← h1]; abel
      obtain ⟨hv1, hValuationAux⟩ := hModelSmooth SampleDomain l hNe19 hNeZero33 C L S hSC _ hTProperty
      have hxS : CyclicIsogenyBounds.pointX2 S = ε⁻¹ := rfl
      have hyS : CyclicIsogenyBounds.V.hInvLogMulLe S = η := rfl
      rw [hxP, hxS] at hv1
      rw [hxP, hAddYEq, hxS, hyS] at hValuationAux
      have hf2 : (CyclicIsogenyBounds.f l).eval₂ (algebraMap SampleDomain L) exists_cusp_expansion *
          (RatFunc.eval (algebraMap SampleDomain L) exists_cusp_expansion (CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.translationSum l C))) ^ 2 =
          (CyclicIsogenyBounds.f l).eval₂ (algebraMap SampleDomain L) ε⁻¹ *
          (RatFunc.eval (algebraMap SampleDomain L) ε⁻¹ (CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.translationSum l C))) ^ 2 := by
        rw [← hPointEq, hEvalF, ← hη, ← mul_pow, ← mul_pow, hValuationAux]
      have hEvalWidth : RatFunc.eval (algebraMap SampleDomain L) exists_cusp_expansion (curveEquationDefect l C) =
          RatFunc.eval (algebraMap SampleDomain L) ε⁻¹ (curveEquationDefect l C) := by
        rw [eval_cubicResidual l C _ _ hEvalNeZero12, eval_cubicResidual l C _ _ hEvalNeZero, hv1, hf2]
      have hDenomEvalNe : (curveEquationDefect l C).denom.eval₂ (algebraMap SampleDomain L) exists_cusp_expansion ≠ 0 := by
        intro h
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hDenomDvd h
        rw [eval₂_pow, eval₂_pow] at this
        exact hEvalNeZero12 (pow_eq_zero_iff (by norm_num) |>.mp (pow_eq_zero_iff (by norm_num) |>.mp this))
      have hNumEval : (curveEquationDefect l C).num.eval₂ (algebraMap SampleDomain L) exists_cusp_expansion =
          RatFunc.eval (algebraMap SampleDomain L) exists_cusp_expansion (curveEquationDefect l C) * (curveEquationDefect l C).denom.eval₂ (algebraMap SampleDomain L) exists_cusp_expansion := by
        unfold RatFunc.eval; rw [div_mul_cancel₀ _ hDenomEvalNe]
      have hValNumEvalLtOne : w ((curveEquationDefect l C).num.eval₂ (algebraMap SampleDomain L) exists_cusp_expansion) < 1 := by
        rw [hNumEval, map_mul, hEvalWidth, mul_comm]
        exact mul_lt_one' (pow_bound_le_counting_bound w hw _ hValLe3) hR
      have hdiff := biquadratic_eval_difference_bounds w hw (curveEquationDefect l C).num hValLe3 (valuation_const_le_one3 w hw x) hValuationEstimate
      have hwc : w ((curveEquationDefect l C).num.eval₂ (algebraMap SampleDomain L) (algebraMap SampleDomain L x)) < 1 := by
        have e : (curveEquationDefect l C).num.eval₂ (algebraMap SampleDomain L) (algebraMap SampleDomain L x) =
            (curveEquationDefect l C).num.eval₂ (algebraMap SampleDomain L) exists_cusp_expansion -
              ((curveEquationDefect l C).num.eval₂ (algebraMap SampleDomain L) exists_cusp_expansion -
                (curveEquationDefect l C).num.eval₂ (algebraMap SampleDomain L) (algebraMap SampleDomain L x)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt hValNumEvalLtOne hdiff)
      rw [eval₂_at_apply] at hwc
      by_contra hNeZero
      rw [hw _ hNeZero] at hwc
      exact lt_irrefl _ hwc
  have hB0 : (curveEquationDefect l C).denom = 1 := by
    by_contra hNonzero
    have hDenomMonic := RatFunc.monic_denom (curveEquationDefect l C)
    have hNotUnit4 : ¬ IsUnit (curveEquationDefect l C).denom := fun hu => hNonzero (hDenomMonic.isUnit_iff.mp hu)
    obtain ⟨q, hQIrreducible, hQDvdDenom⟩ := WfDvdMonoid.exists_irreducible_factor hNotUnit4 (RatFunc.denom_ne_zero _)
    have hQDvdProduct : q ∣ ∏ T ∈ nonzeroPointFinset l C, (X - Polynomial.C (CyclicIsogenyBounds.pointX2 T)) := by
      have h1 := hQDvdDenom.trans hDenomDvd
      rw [← pow_mul] at h1
      have h2 := hQIrreducible.prime.dvd_of_dvd_pow h1
      rwa [polynomial_eq_prod] at h2
    obtain ⟨T, hT, hQDvdLinear⟩ := (hQIrreducible.prime.dvd_finsetProd_iff _).mp hQDvdProduct
    have hQAssociatedLinear := hQIrreducible.associated_of_dvd (irreducible_X_sub_C _) hQDvdLinear
    have hLinearDvdDenom : (X - Polynomial.C (CyclicIsogenyBounds.pointX2 T)) ∣ (curveEquationDefect l C).denom := hQAssociatedLinear.symm.dvd.trans hQDvdDenom
    rw [dvd_iff_isRoot] at hLinearDvdDenom
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (curveEquationDefect l C)
    have h3 := congrArg (Polynomial.eval (CyclicIsogenyBounds.pointX2 T)) huv
    have hDenomEvalZero : ((curveEquationDefect l C).denom).eval (CyclicIsogenyBounds.pointX2 T) = 0 := hLinearDvdDenom
    rw [eval_add, eval_mul, eval_mul, hroots T hT, hDenomEvalZero, eval_one] at h3
    simp at h3
  have hWidthEqMapNum : curveEquationDefect l C = algebraMap SampleDomain[X] (RatFunc SampleDomain) (curveEquationDefect l C).num := by
    conv_lhs => rw [← RatFunc.num_div_denom (curveEquationDefect l C)]
    rw [hB0, map_one, div_one]
  rw [hWidthEqMapNum] at hR ⊢
  rw [RatFunc.eval_algebraMap] at hR
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hR
  by_contra hNonzero
  have := one_le_abv_eval_inv w hw hε hε0 (curveEquationDefect l C).num (fun h => hNonzero (by rw [h, map_zero]))
  exact absurd hR (not_lt.mpr this)

end Main

end

end CyclicIsogenyBounds.V.ShiftedXCubicProof

namespace CyclicIsogenyBounds.V

open Polynomial CyclicIsogenyBounds.V.ShiftedXCubicProof

theorem shiftedX_cubic_identity_proof : CyclicIsogenyBounds.V.ShiftedXCubicIdentity := by
  intro SampleDomain _ _ _ l hNe19 hNeZero33 C _
  exact sub_eq_zero.mp (cubicResidual_eq_zero CyclicIsogenyBounds.V.translation_invariance_proof l hNe19 hNeZero33 C)

theorem normalized_cubic_identity_proof : CyclicIsogenyBounds.V.NormalizedShiftedXCubicIdentity := by
  intro SampleDomain _ _ _ l hNe19 hNeZero33 C _
  have hcard : 0 < CyclicIsogenyBounds.legendreSubgroupCard l C := Nat.card_pos
  have hn : (CyclicIsogenyBounds.legendreSubgroupCard l C : SampleDomain) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hnR : (CyclicIsogenyBounds.legendreSubgroupCard l C : RatFunc SampleDomain) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hWidthProperty := shiftedX_cubic_identity_proof SampleDomain l hNe19 hNeZero33 C
  obtain ⟨N, hN⟩ := shiftedX_mul_kernelSq_poly l C
  have hSqNe : CyclicIsogenyBounds.subgroupXProduct l C ^ 2 ≠ 0 := pow_ne_zero _ (kernelPoly_ne_zero l C)
  generalize CyclicIsogenyBounds.subgroupXProduct l C ^ 2 = E at hN hSqNe
  have hAlgENeZero : algebraMap SampleDomain[X] (RatFunc SampleDomain) E ≠ 0 := RatFunc.algebraMap_ne_zero hSqNe
  have hX : CyclicIsogenyBounds.V.translationSum l C = algebraMap SampleDomain[X] (RatFunc SampleDomain) N / algebraMap SampleDomain[X] (RatFunc SampleDomain) E := by
    rw [eq_div_iff hAlgENeZero]; exact hN
  have hCE : Polynomial.C (CyclicIsogenyBounds.legendreSubgroupCard l C : SampleDomain) * E ≠ 0 := mul_ne_zero (C_ne_zero.mpr hn) hSqNe
  have hQuotientRep : CyclicIsogenyBounds.V.weightedPointHeight l C = algebraMap SampleDomain[X] (RatFunc SampleDomain) (N + Polynomial.C (CyclicIsogenyBounds.legendreA2Coeff l / 3) * E) /
      algebraMap SampleDomain[X] (RatFunc SampleDomain) (Polynomial.C (CyclicIsogenyBounds.legendreSubgroupCard l C : SampleDomain) * E) := by
    rw [CyclicIsogenyBounds.V.weightedPointHeight, hX]
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, map_natCast]
    field_simp
  have hd : CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.weightedPointHeight l C) = CyclicIsogenyBounds.ratFuncDerivative (CyclicIsogenyBounds.V.translationSum l C) / (CyclicIsogenyBounds.legendreSubgroupCard l C : RatFunc SampleDomain) := by
    rw [hQuotientRep, ratFuncDerivative_div2 _ _ hCE, hX, ratFuncDerivative_div2 _ _ hSqNe]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_natCast, zero_mul, zero_add,
      mul_zero, add_zero, map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      map_natCast, map_zero]
    field_simp
    ring
  have hgh : aeval (CyclicIsogenyBounds.V.weightedPointHeight l C) (CyclicIsogenyBounds.normalizedQuotientCubic l C) = aeval (CyclicIsogenyBounds.V.translationSum l C) (CyclicIsogenyBounds.g l C) /
      (CyclicIsogenyBounds.legendreSubgroupCard l C : RatFunc SampleDomain) ^ 3 := by
    have hScaledDifference : (algebraMap SampleDomain (RatFunc SampleDomain) (CyclicIsogenyBounds.legendreSubgroupCard l C : SampleDomain)) * CyclicIsogenyBounds.V.weightedPointHeight l C -
        algebraMap SampleDomain (RatFunc SampleDomain) (CyclicIsogenyBounds.legendreA2Coeff l / 3) = CyclicIsogenyBounds.V.translationSum l C := by
      rw [CyclicIsogenyBounds.V.weightedPointHeight, map_natCast]; field_simp; ring
    rw [CyclicIsogenyBounds.normalizedQuotientCubic, aeval_mul, aeval_comp, aeval_C]
    simp only [map_sub, map_mul, aeval_C, aeval_X]
    rw [hScaledDifference]
    simp only [one_div, map_inv₀, map_pow, map_natCast]
    field_simp
  rw [hd, hgh, div_pow, mul_div_assoc', ← hWidthProperty]
  field_simp

end CyclicIsogenyBounds.V
