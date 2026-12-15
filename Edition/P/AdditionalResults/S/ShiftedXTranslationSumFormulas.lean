/- Reading edition
Computes logarithmic derivatives of root products and evaluates the shifted abscissa and
its derivative at a point outside the subgroup, expressing them as sums of translated
abscissas, yielding translation invariance.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CyclicIsogenyBounds.V.ShiftedXTranslationSums

open Polynomial

noncomputable section

section HasBoundedAnnihilatingPolynomial

universe u

variable {SampleDomain : Type u} [Field SampleDomain]

theorem algebraMap_ratFunc_injective : Function.Injective (algebraMap SampleDomain[X] (RatFunc SampleDomain)) :=
  IsFractionRing.injective SampleDomain[X] (RatFunc SampleDomain)

theorem algebraMap_ratFunc_ne_zero {q : SampleDomain[X]} (hq : q ≠ 0) : algebraMap SampleDomain[X] (RatFunc SampleDomain) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero hq

theorem num_mul_eq_mul_denom (p q : SampleDomain[X]) (hq : q ≠ 0) :
    p * (algebraMap SampleDomain[X] (RatFunc SampleDomain) p / algebraMap SampleDomain[X] (RatFunc SampleDomain) q).denom =
      (algebraMap SampleDomain[X] (RatFunc SampleDomain) p / algebraMap SampleDomain[X] (RatFunc SampleDomain) q).num * q := by
  set z := algebraMap SampleDomain[X] (RatFunc SampleDomain) p / algebraMap SampleDomain[X] (RatFunc SampleDomain) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have e : algebraMap SampleDomain[X] (RatFunc SampleDomain) z.num / algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom = z :=
    RatFunc.num_div_denom z
  rw [hz, div_eq_div_iff (algebraMap_ratFunc_ne_zero hd) (algebraMap_ratFunc_ne_zero hq)] at e
  apply algebraMap_ratFunc_injective
  simp only [map_mul]
  linear_combination -e

theorem derivative_div (p q : SampleDomain[X]) (hq : q ≠ 0) :
    ratFuncDerivative (algebraMap SampleDomain[X] (RatFunc SampleDomain) p / algebraMap SampleDomain[X] (RatFunc SampleDomain) q) =
      algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative p * q - p * derivative q) /
        algebraMap SampleDomain[X] (RatFunc SampleDomain) q ^ 2 := by
  have h1 := num_mul_eq_mul_denom p q hq
  set z := algebraMap SampleDomain[X] (RatFunc SampleDomain) p / algebraMap SampleDomain[X] (RatFunc SampleDomain) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have H1 := congrArg (algebraMap SampleDomain[X] (RatFunc SampleDomain)) h1
  have H2 := congrArg (algebraMap SampleDomain[X] (RatFunc SampleDomain)) h2
  simp only [map_mul, map_add] at H1 H2
  unfold ratFuncDerivative
  rw [div_eq_div_iff (pow_ne_zero 2 (algebraMap_ratFunc_ne_zero hd)) (pow_ne_zero 2 (algebraMap_ratFunc_ne_zero hq))]
  simp only [map_sub, map_mul]
  linear_combination (-(algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom * algebraMap SampleDomain[X] (RatFunc SampleDomain) q)) * H2 +
    (algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative z.denom) * algebraMap SampleDomain[X] (RatFunc SampleDomain) q +
      algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative q) * algebraMap SampleDomain[X] (RatFunc SampleDomain) z.denom) * H1

theorem eval_algebraMap_div {L : Type u} [Field L] (φ : SampleDomain →+* L) (a : L) (p q : SampleDomain[X])
    (hq : q.eval₂ φ a ≠ 0) :
    RatFunc.eval φ a (algebraMap SampleDomain[X] (RatFunc SampleDomain) p / algebraMap SampleDomain[X] (RatFunc SampleDomain) q) =
      p.eval₂ φ a / q.eval₂ φ a := by
  have hqPos2 : q ≠ 0 := by rintro rfl; simp at hq
  have h1 := num_mul_eq_mul_denom p q hqPos2
  set z := algebraMap SampleDomain[X] (RatFunc SampleDomain) p / algebraMap SampleDomain[X] (RatFunc SampleDomain) q with hz
  have e := congrArg (eval₂ φ a) h1
  simp only [eval₂_mul] at e
  have hden : z.denom.eval₂ φ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    have hn : z.num.eval₂ φ a = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    have := congrArg (eval₂ φ a) huv
    simp [eval₂_mul, eval₂_add, h0, hn] at this
  unfold RatFunc.eval
  rw [div_eq_div_iff hden hq]
  linear_combination -e

def IsQuotientDerivEval {L : Type u} [Field L] (φ : SampleDomain →+* L) (a : L) (z : RatFunc SampleDomain) (v w : L) : Prop :=
  ∃ p q : SampleDomain[X], q.eval₂ φ a ≠ 0 ∧
    z = algebraMap SampleDomain[X] (RatFunc SampleDomain) p / algebraMap SampleDomain[X] (RatFunc SampleDomain) q ∧
    v = p.eval₂ φ a / q.eval₂ φ a ∧
    w = (derivative p * q - p * derivative q).eval₂ φ a / q.eval₂ φ a ^ 2

theorem IsQuotientDerivEval.eval_and_deriv_eq {L : Type u} [Field L] {φ : SampleDomain →+* L} {a : L} {z : RatFunc SampleDomain} {v w : L}
    (h : IsQuotientDerivEval φ a z v w) : RatFunc.eval φ a z = v ∧ RatFunc.eval φ a (ratFuncDerivative z) = w := by
  obtain ⟨p, q, hq, rfl, rfl, rfl⟩ := h
  have hqPos2 : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨eval_algebraMap_div φ a p q hq, ?_⟩
  rw [derivative_div p q hqPos2, ← map_pow, eval_algebraMap_div φ a _ _ (by rw [eval₂_pow]; exact pow_ne_zero 2 hq),
    eval₂_pow]

theorem IsQuotientDerivEval.add {L : Type u} [Field L] {φ : SampleDomain →+* L} {a : L} {hOneLeZ2 dvd_of_hat_eq_zero : RatFunc SampleDomain} {v1 hWidthBound v2 periodVector3 : L}
    (h1 : IsQuotientDerivEval φ a hOneLeZ2 v1 hWidthBound) (h2 : IsQuotientDerivEval φ a dvd_of_hat_eq_zero v2 periodVector3) : IsQuotientDerivEval φ a (hOneLeZ2 + dvd_of_hat_eq_zero) (v1 + v2) (hWidthBound + periodVector3) := by
  obtain ⟨p1, hFirstProp, hFirstBound, rfl, rfl, rfl⟩ := h1
  obtain ⟨p2, hSecondProp, hTwoLe, rfl, rfl, rfl⟩ := h2
  have hFirstNeZero : hFirstProp ≠ 0 := by rintro rfl; simp at hFirstBound
  have hSecondNeZero : hSecondProp ≠ 0 := by rintro rfl; simp at hTwoLe
  refine ⟨p1 * hSecondProp + p2 * hFirstProp, hFirstProp * hSecondProp, by rw [eval₂_mul]; exact mul_ne_zero hFirstBound hTwoLe, ?_, ?_, ?_⟩
  · rw [div_add_div _ _ (algebraMap_ratFunc_ne_zero hFirstNeZero) (algebraMap_ratFunc_ne_zero hSecondNeZero)]
    simp only [map_add, map_mul]
    ring
  · simp only [eval₂_mul, eval₂_add]
    field_simp
  · simp only [derivative_mul, derivative_add, eval₂_mul, eval₂_add, eval₂_sub]
    field_simp
    ring

theorem IsQuotientDerivEval.topPath {L : Type u} [Field L] (φ : SampleDomain →+* L) (a : L) : IsQuotientDerivEval φ a 0 0 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem IsQuotientDerivEval.sum2 {L : Type u} [Field L] {φ : SampleDomain →+* L} {a : L} {ι : Type*} (s : Finset ι)
    (z : ι → RatFunc SampleDomain) (v w : ι → L) (h : ∀ i ∈ s, IsQuotientDerivEval φ a (z i) (v i) (w i)) :
    IsQuotientDerivEval φ a (∑ i ∈ s, z i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsQuotientDerivEval.topPath φ a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end HasBoundedAnnihilatingPolynomial

end

end CyclicIsogenyBounds.V.ShiftedXTranslationSums

namespace CyclicIsogenyBounds.V.ShiftedXTranslationSums

open Polynomial

noncomputable section

section LogDeriv

universe u

variable {SampleDomain : Type u} [Field SampleDomain]

theorem X_sub_const_ne_zero (c : SampleDomain) : (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c) ≠ 0 := by
  have : RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c = algebraMap SampleDomain[X] (RatFunc SampleDomain) (X - Polynomial.C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this]; exact algebraMap_ratFunc_ne_zero (X_sub_C_ne_zero c)

theorem logDeriv_X_sub_C_mul (c : SampleDomain) (E : SampleDomain[X]) (S1 WeightedMaximum : RatFunc SampleDomain) (hE : E ≠ 0)
    (h1 : algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative E) / algebraMap SampleDomain[X] (RatFunc SampleDomain) E = S1)
    (h2 : algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (derivative E) * E - derivative E ^ 2) /
        algebraMap SampleDomain[X] (RatFunc SampleDomain) E ^ 2 = -WeightedMaximum) :
    (X - Polynomial.C c) * E ≠ 0 ∧
    algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative ((X - Polynomial.C c) * E)) /
        algebraMap SampleDomain[X] (RatFunc SampleDomain) ((X - Polynomial.C c) * E) =
      1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c) + S1 ∧
    algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (derivative ((X - Polynomial.C c) * E)) *
          ((X - Polynomial.C c) * E) - derivative ((X - Polynomial.C c) * E) ^ 2) /
        algebraMap SampleDomain[X] (RatFunc SampleDomain) ((X - Polynomial.C c) * E) ^ 2 =
      -(1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c) ^ 2 + WeightedMaximum) := by
  have hu := X_sub_const_ne_zero c
  have hEll := algebraMap_ratFunc_ne_zero hE
  have hxu : algebraMap SampleDomain[X] (RatFunc SampleDomain) (X - Polynomial.C c) =
      RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  refine ⟨mul_ne_zero (X_sub_C_ne_zero _) hE, ?_, ?_⟩
  · rw [← h1]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, hxu]
    field_simp
  · rw [neg_add, ← h2]
    simp only [derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, map_sub, map_pow, hxu]
    field_simp
    ring

theorem prod_X_sub_C_logDerivative {ι : Type*} (s : Finset ι) (c : ι → SampleDomain) :
    (∏ i ∈ s, (X - Polynomial.C (c i))) ≠ 0 ∧
    algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) /
        algebraMap SampleDomain[X] (RatFunc SampleDomain) (∏ i ∈ s, (X - Polynomial.C (c i))) =
      ∑ i ∈ s, 1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (c i)) ∧
    algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) *
          (∏ i ∈ s, (X - Polynomial.C (c i))) - derivative (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2) /
        algebraMap SampleDomain[X] (RatFunc SampleDomain) (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2 =
      -∑ i ∈ s, 1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (c i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hE, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact logDeriv_X_sub_C_mul (c i) _ _ _ hE h1 h2

end LogDeriv

end

end CyclicIsogenyBounds.V.ShiftedXTranslationSums

namespace CyclicIsogenyBounds.V.ShiftedXTranslationSums

open Polynomial

noncomputable section

section SymplecticBounds

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]

theorem nonzeroSubgroupPoints_finite (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] :
    (nonzeroSubgroupPoints l C).Finite :=
  (Set.toFinite (C : Set (legendreCurveAt l).toAffine.Point)).sdiff

theorem card_eq_finite_card_add_one (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] :
    legendreSubgroupCard l C = (nonzeroSubgroupPoints_finite l C).toFinset.card + 1 := by
  unfold legendreSubgroupCard
  rw [← Set.ncard_eq_toFinset_card _ (nonzeroSubgroupPoints_finite l C),
    Set.ncard_sdiff_singleton_add_one C.zero_mem (Set.toFinite _)]
  exact Nat.card_coe_set_eq _

theorem cubic_eq_mul (l : SampleDomain) : algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) =
    RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) l) := by
  simp [f, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem algebraMap_derivative_legendre (l : SampleDomain) : algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (f l)) =
    3 * RatFunc.X ^ 2 - 2 * (1 + algebraMap SampleDomain (RatFunc SampleDomain) l) * RatFunc.X +
      algebraMap SampleDomain (RatFunc SampleDomain) l := by
  simp [f, derivative_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  ring

theorem eval_legendre (l c : SampleDomain) : (f l).eval c = c * (c - 1) * (c - l) := by simp [f]

theorem eval_derivative_legendre (l c : SampleDomain) : (derivative (f l)).eval c = 3 * c ^ 2 - 2 * (1 + l) * c + l := by
  simp [f, derivative_mul]; ring

theorem term_partial_fraction_identity (l c : SampleDomain) :
    algebraMap SampleDomain (RatFunc SampleDomain) ((derivative (f l)).eval c) /
        (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c) +
      2 * algebraMap SampleDomain (RatFunc SampleDomain) ((f l).eval c) /
        (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c) ^ 2 =
    RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c -
      algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (f l)) *
        (1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c)) +
      2 * algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) *
        (1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c) ^ 2) := by
  have hu := X_sub_const_ne_zero c
  rw [cubic_eq_mul, algebraMap_derivative_legendre, eval_legendre, eval_derivative_legendre]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  field_simp
  ring

end SymplecticBounds

end

end CyclicIsogenyBounds.V.ShiftedXTranslationSums

namespace CyclicIsogenyBounds.V.ShiftedXTranslationSums

open Polynomial

noncomputable section

theorem card_cast_ne_zero {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] : (legendreSubgroupCard l C : RatFunc SampleDomain) ≠ 0 := by
  rw [← map_natCast (algebraMap SampleDomain (RatFunc SampleDomain))]
  refine (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ?_)
  rw [card_eq_finite_card_add_one l C]; exact Nat.succ_ne_zero _

end

end CyclicIsogenyBounds.V.ShiftedXTranslationSums

namespace CyclicIsogenyBounds.V

open Polynomial CyclicIsogenyBounds.V.ShiftedXTranslationSums

theorem normalized_shiftedX_decomposition_proof : NormalizedShiftedXDecomposition := by
  intro SampleDomain _ _ _ l C _
  have hfin := nonzeroSubgroupPoints_finite l C
  have hn := card_cast_ne_zero l C
  obtain ⟨hD, hD1, hRoots⟩ := prod_X_sub_C_logDerivative hfin.toFinset (fun T => pointX2 T)
  have hProdEq : subgroupXProduct l C = ∏ T ∈ hfin.toFinset, (X - Polynomial.C (pointX2 T)) :=
    finprod_mem_eq_finite_toFinset_prod _ hfin
  have hFormula : subgroupLogDerivative l C = (1 / (legendreSubgroupCard l C : RatFunc SampleDomain)) *
      ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) := by
    rw [← hD1, subgroupLogDerivative, hProdEq]
    field_simp
  have hRatFuncEq : ratFuncDerivative (subgroupLogDerivative l C) = (1 / (legendreSubgroupCard l C : RatFunc SampleDomain)) *
      -∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) ^ 2 := by
    rw [← hRoots]
    have e : subgroupLogDerivative l C = algebraMap SampleDomain[X] (RatFunc SampleDomain)
        (Polynomial.C (1 / (legendreSubgroupCard l C : SampleDomain)) * derivative (∏ T ∈ hfin.toFinset, (X - Polynomial.C (pointX2 T)))) /
        algebraMap SampleDomain[X] (RatFunc SampleDomain) (∏ T ∈ hfin.toFinset, (X - Polynomial.C (pointX2 T))) := by
      rw [subgroupLogDerivative, hProdEq, map_mul, RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
      field_simp
    rw [e, derivative_div _ _ hD]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, map_sub, map_pow,
      RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
    field_simp
  have hsum : ∑ᶠ T ∈ nonzeroSubgroupPoints l C,
      (algebraMap SampleDomain (RatFunc SampleDomain) ((derivative (f l)).eval (pointX2 T)) /
          (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) +
        2 * algebraMap SampleDomain (RatFunc SampleDomain) ((f l).eval (pointX2 T)) /
          (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) ^ 2) =
      (hfin.toFinset.card : RatFunc SampleDomain) * RatFunc.X -
        algebraMap SampleDomain (RatFunc SampleDomain) (∑ T ∈ hfin.toFinset, pointX2 T) -
        algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (f l)) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) +
        2 * algebraMap SampleDomain[X] (RatFunc SampleDomain) (f l) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [term_partial_fraction_identity, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, map_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hsx : subgroupXSum l C = ∑ T ∈ hfin.toFinset, pointX2 T := finsum_mem_eq_finite_toFinset_sum _ hfin
  unfold weightedPointHeight translationSum M p
  rw [hsum, hRatFuncEq, hFormula, hsx]
  have hcard : (legendreSubgroupCard l C : RatFunc SampleDomain) = (hfin.toFinset.card : RatFunc SampleDomain) + 1 := by
    rw [card_eq_finite_card_add_one l C]; push_cast; ring
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) = A
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) (pointX2 T)) ^ 2 = B
  simp only [map_div₀, map_sub, map_natCast]
  rw [hcard] at hn ⊢
  field_simp
  ring

end CyclicIsogenyBounds.V

namespace CyclicIsogenyBounds.V.ShiftedXTranslationSums

open Polynomial WeierstrassCurve.Affine

noncomputable section

section AffinePointSums

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain] {L : Type} [Field L] [Algebra SampleDomain L] [DecidableEq L]

theorem nonsingular_equation (l : SampleDomain) {x y : SampleDomain} (h : (legendreCurveAt l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + legendreA2Coeff l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [legendreCurveAt] at e
  linear_combination e

theorem nonsingular_equation_baseChange (l : SampleDomain) {x y : L} (h : ((legendreCurveAt l).toAffine⁄L).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap SampleDomain L (legendreA2Coeff l) * x ^ 2 + algebraMap SampleDomain L l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [legendreCurveAt] at e
  linear_combination e

theorem x_add_add_x_sub_formula (l : SampleDomain) (S : ((legendreCurveAt l).toAffine⁄L).Point) (T : (legendreCurveAt l).toAffine.Point)
    (hS0 : S ≠ 0) (hTNeZero5 : T ≠ 0) (h1 : S ≠ quarterMin l L T) (h2 : S ≠ quarterMin l L (-T)) :
    pointX2 S - algebraMap SampleDomain L (pointX2 T) ≠ 0 ∧
    pointX2 (S + quarterMin l L T) + pointX2 (S + quarterMin l L (-T)) =
      2 * algebraMap SampleDomain L (pointX2 T) +
        2 * algebraMap SampleDomain L ((derivative (f l)).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) +
        4 * algebraMap SampleDomain L ((f l).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) ^ 2 ∧
    hInvLogMulLe (S + quarterMin l L T) + hInvLogMulLe (S + quarterMin l L (-T)) =
      2 * hInvLogMulLe S * (-(algebraMap SampleDomain L ((derivative (f l)).eval (pointX2 T)) /
          (pointX2 S - algebraMap SampleDomain L (pointX2 T)) ^ 2) -
        4 * algebraMap SampleDomain L ((f l).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) ^ 3) := by
  rcases S with _ | ⟨pointValue, frameCoordinate, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨coord9, scaledProfile, hT⟩
  · exact absurd rfl hTNeZero5
  obtain ⟨hT', hbc⟩ : ∃ h', quarterMin l L (.some coord9 scaledProfile hT) =
      .some (W' := (legendreCurveAt l).toAffine⁄L) (algebraMap SampleDomain L coord9) (algebraMap SampleDomain L scaledProfile) h' := ⟨_, rfl⟩
  have hx : pointValue ≠ algebraMap SampleDomain L coord9 := by
    intro hx
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT')).mp hx with h | h
    · exact h1 (h.trans hbc.symm)
    · exact h2 (by rw [map_neg, hbc]; exact h)
  have hs : pointValue - algebraMap SampleDomain L coord9 ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨hT'', hNegEq3⟩ : ∃ h', quarterMin l L (-(.some coord9 scaledProfile hT)) =
      .some (W' := (legendreCurveAt l).toAffine⁄L) (algebraMap SampleDomain L coord9)
        (algebraMap SampleDomain L ((legendreCurveAt l).toAffine.negY coord9 scaledProfile)) h' := ⟨_, rfl⟩
  rw [hbc, hNegEq3, Point.add_some (fun h => hx h.1), Point.add_some (fun h => hx h.1)]
  have hSEq := nonsingular_equation_baseChange l hS
  have eT := congrArg (algebraMap SampleDomain L) (nonsingular_equation l hT)
  simp only [map_add, map_mul, map_pow] at eT
  have hneg : algebraMap SampleDomain L ((legendreCurveAt l).toAffine.negY coord9 scaledProfile) = -algebraMap SampleDomain L scaledProfile := by simp [legendreCurveAt]
  simp only [pointX2, hInvLogMulLe, addY, negAddY, addX, negY, slope_of_X_ne hx, hneg, eval_legendre, eval_derivative_legendre]
  simp only [legendreCurveAt, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.baseChange, map_zero, zero_mul, add_zero, sub_zero, neg_sub, neg_zero]
  have hA : algebraMap SampleDomain L (legendreA2Coeff l) = -(1 + algebraMap SampleDomain L l) := by simp [legendreA2Coeff]
  rw [hA] at hSEq eT
  simp only [hA, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  refine ⟨hs, ?_, ?_⟩
  · field_simp
    linear_combination 2 * hSEq + 2 * eT
  · field_simp
    linear_combination (-2 * frameCoordinate) * hSEq + (-6 * frameCoordinate) * eT

end AffinePointSums

end

end CyclicIsogenyBounds.V.ShiftedXTranslationSums

namespace CyclicIsogenyBounds.V.ShiftedXTranslationSums

open Polynomial WeierstrassCurve.Affine

noncomputable section

section AuxLemmas4

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]

theorem evalPair_X {L : Type} [Field L] (φ : SampleDomain →+* L) (a : L) :
    IsQuotientDerivEval φ a (RatFunc.X : RatFunc SampleDomain) a 1 :=
  ⟨X, 1, by simp, by simp [RatFunc.algebraMap_X], by simp, by simp⟩

theorem evalPair_term {L : Type} [Field L] (φ : SampleDomain →+* L) (a : L) (c d e : SampleDomain) (h : a - φ c ≠ 0) :
    IsQuotientDerivEval φ a
      (algebraMap SampleDomain (RatFunc SampleDomain) d / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c) +
        2 * algebraMap SampleDomain (RatFunc SampleDomain) e / (RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c) ^ 2)
      (φ d / (a - φ c) + 2 * φ e / (a - φ c) ^ 2)
      (-(φ d / (a - φ c) ^ 2) - 4 * φ e / (a - φ c) ^ 3) := by
  have hu := X_sub_const_ne_zero c
  refine ⟨Polynomial.C d * (X - Polynomial.C c) + Polynomial.C e + Polynomial.C e,
    (X - Polynomial.C c) ^ 2, by rw [eval₂_pow]; simpa using pow_ne_zero 2 h, ?_, ?_, ?_⟩
  · have e1 : algebraMap SampleDomain[X] (RatFunc SampleDomain) (X - Polynomial.C c) =
        RatFunc.X - algebraMap SampleDomain (RatFunc SampleDomain) c := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have e2 : ∀ t : SampleDomain, algebraMap SampleDomain[X] (RatFunc SampleDomain) (Polynomial.C t) = algebraMap SampleDomain (RatFunc SampleDomain) t := by
      intro t; simp [RatFunc.algebraMap_C]
    simp only [map_add, map_mul, map_pow, e1, e2]
    field_simp
    ring
  · simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    field_simp
    ring
  · simp only [derivative_add, derivative_mul, derivative_sub, derivative_pow, derivative_X,
      derivative_C, eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one,
      eval₂_zero, eval₂_natCast, zero_mul, zero_add, add_zero, sub_zero, mul_one, map_ofNat, map_natCast, Nat.cast_ofNat, eval₂_ofNat]
    field_simp
    ring

theorem mem_nonzero_toFinset (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C]
    (T : (legendreCurveAt l).toAffine.Point) : T ∈ (nonzeroSubgroupPoints_finite l C).toFinset ↔ T ∈ C ∧ T ≠ 0 := by
  simp [nonzeroSubgroupPoints]

theorem sum_neg_reindex {M : Type*} [AddCommMonoid M] (l : SampleDomain)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] (g : (legendreCurveAt l).toAffine.Point → M) :
    ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset, g (-T) = ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset, g T := by
  apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
  · intro T hT
    rw [mem_nonzero_toFinset] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T hT
    rw [mem_nonzero_toFinset] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T _; simp
  · intro T _; simp
  · intro T _; rfl

theorem xCoord_neg (l : SampleDomain) (T : (legendreCurveAt l).toAffine.Point) : pointX2 (-T) = pointX2 T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem coe_eq_insert_zero (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) :
    (C : Set (legendreCurveAt l).toAffine.Point) = insert 0 (nonzeroSubgroupPoints l C) := by
  rw [nonzeroSubgroupPoints, Set.insert_sdiff_singleton, Set.insert_eq_of_mem C.zero_mem]

theorem finsum_eq_zero_add_sum {M : Type*} [AddCommMonoid M] (l : SampleDomain)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] (g : (legendreCurveAt l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (legendreCurveAt l).toAffine.Point), g T =
      g 0 + ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset, g T := by
  rw [coe_eq_insert_zero, finsum_mem_insert _ (by simp [nonzeroSubgroupPoints]) (nonzeroSubgroupPoints_finite l C),
    finsum_mem_eq_finite_toFinset_sum _ (nonzeroSubgroupPoints_finite l C)]

theorem finsum_translate {M : Type*} [AddCommMonoid M] (l : SampleDomain)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) (U : (legendreCurveAt l).toAffine.Point) (hU : U ∈ C)
    (g : (legendreCurveAt l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (legendreCurveAt l).toAffine.Point), g (U + T) =
      ∑ᶠ T ∈ (C : Set (legendreCurveAt l).toAffine.Point), g T := by
  apply finsum_mem_eq_of_bijOn (fun T => U + T)
  · refine ⟨fun T hT => C.add_mem hU hT, fun T _ T' _ h => add_left_cancel h, fun T hT => ?_⟩
    exact ⟨-U + T, C.add_mem (C.neg_mem hU) hT, by simp⟩
  · intro T _; rfl

variable [CharZero SampleDomain] {L : Type} [Field L] [Algebra SampleDomain L] [DecidableEq L]

omit [DecidableEq L] in
theorem two_ne_zero_of_algebra (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [Algebra SampleDomain L] : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap SampleDomain L) 2]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem evalPair_shiftedX (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] (a : L)
    (h : ∀ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset, a - algebraMap SampleDomain L (pointX2 T) ≠ 0) :
    IsQuotientDerivEval (algebraMap SampleDomain L) a (translationSum l C)
      (a + ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset,
        (algebraMap SampleDomain L ((derivative (f l)).eval (pointX2 T)) / (a - algebraMap SampleDomain L (pointX2 T)) +
          2 * algebraMap SampleDomain L ((f l).eval (pointX2 T)) / (a - algebraMap SampleDomain L (pointX2 T)) ^ 2))
      (1 + ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset,
        (-(algebraMap SampleDomain L ((derivative (f l)).eval (pointX2 T)) / (a - algebraMap SampleDomain L (pointX2 T)) ^ 2) -
          4 * algebraMap SampleDomain L ((f l).eval (pointX2 T)) / (a - algebraMap SampleDomain L (pointX2 T)) ^ 3)) := by
  unfold translationSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (nonzeroSubgroupPoints_finite l C)]
  exact (evalPair_X _ a).add (IsQuotientDerivEval.sum2 _ _ _ _ fun T hT => evalPair_term _ a _ _ _ (h T hT))

theorem translate_point_formula (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C]
    (S : ((legendreCurveAt l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ quarterMin l L T) :
    S ≠ 0 ∧ ∀ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset,
      pointX2 S - algebraMap SampleDomain L (pointX2 T) ≠ 0 ∧
      pointX2 (S + quarterMin l L T) + pointX2 (S + quarterMin l L (-T)) =
        2 * algebraMap SampleDomain L (pointX2 T) +
          2 * algebraMap SampleDomain L ((derivative (f l)).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) +
          4 * algebraMap SampleDomain L ((f l).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) ^ 2 ∧
      hInvLogMulLe (S + quarterMin l L T) + hInvLogMulLe (S + quarterMin l L (-T)) =
        2 * hInvLogMulLe S * (-(algebraMap SampleDomain L ((derivative (f l)).eval (pointX2 T)) /
            (pointX2 S - algebraMap SampleDomain L (pointX2 T)) ^ 2) -
          4 * algebraMap SampleDomain L ((f l).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) ^ 3) := by
  have hS0 : S ≠ 0 := by simpa using hSC 0 C.zero_mem
  refine ⟨hS0, fun T hT => ?_⟩
  rw [mem_nonzero_toFinset] at hT
  exact x_add_add_x_sub_formula l S T hS0 hT.2 (hSC T hT.1) (hSC (-T) (C.neg_mem hT.1))

end AuxLemmas4

end

end CyclicIsogenyBounds.V.ShiftedXTranslationSums

namespace CyclicIsogenyBounds.V

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.V.ShiftedXTranslationSums

theorem shiftedX_translation_sum_proof : ShiftedXTranslationSum := by
  intro SampleDomain _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := translate_point_formula l C S hSC
  have hrep := evalPair_shiftedX l C (pointX2 S) (fun T hT => (key T hT).1)
  rw [hrep.eval_and_deriv_eq.1, finsum_mem_eq_finite_toFinset_sum _ (nonzeroSubgroupPoints_finite l C)]
  congr 1
  have hr := sum_neg_reindex l C (fun T => pointX2 (S + quarterMin l L T) - algebraMap SampleDomain L (pointX2 T))
  simp only [xCoord_neg] at hr
  have h2 : (2 : L) * ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset,
        (pointX2 (S + quarterMin l L T) - algebraMap SampleDomain L (pointX2 T)) =
      2 * ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset,
        (algebraMap SampleDomain L ((derivative (f l)).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) +
          2 * algebraMap SampleDomain L ((f l).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) ^ 2) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, hx, -⟩ := key T hT
    linear_combination hx
  exact (mul_left_cancel₀ (two_ne_zero_of_algebra SampleDomain) h2).symm

theorem shiftedX_derivative_translation_sum_proof : ShiftedXDerivativeTranslationSum := by
  intro SampleDomain _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := translate_point_formula l C S hSC
  have hrep := evalPair_shiftedX l C (pointX2 S) (fun T hT => (key T hT).1)
  rw [hrep.eval_and_deriv_eq.2, finsum_eq_zero_add_sum l C (fun T => hInvLogMulLe (S + quarterMin l L T))]
  simp only [map_zero, add_zero]
  rw [mul_add, mul_one]
  congr 1
  have hr := sum_neg_reindex l C (fun T => hInvLogMulLe (S + quarterMin l L T))
  have h2 : (2 : L) * ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset, hInvLogMulLe (S + quarterMin l L T) =
      2 * (hInvLogMulLe S * ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset,
        (-(algebraMap SampleDomain L ((derivative (f l)).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) ^ 2) -
          4 * algebraMap SampleDomain L ((f l).eval (pointX2 T)) / (pointX2 S - algebraMap SampleDomain L (pointX2 T)) ^ 3)) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, -, hy⟩ := key T hT
    linear_combination hy
  exact (mul_left_cancel₀ (two_ne_zero_of_algebra SampleDomain) h2).symm

end CyclicIsogenyBounds.V

namespace CyclicIsogenyBounds.V.ShiftedXTranslationSums

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] {L : Type} [Field L] [Algebra SampleDomain L]
  [DecidableEq L]

theorem translate_avoids_subgroup (l : SampleDomain) (C : AddSubgroup (legendreCurveAt l).toAffine.Point)
    (S : ((legendreCurveAt l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ quarterMin l L T) (U : (legendreCurveAt l).toAffine.Point)
    (hU : U ∈ C) : ∀ T ∈ C, S + quarterMin l L U ≠ quarterMin l L T := by
  intro T hT h
  apply hSC (T - U) (C.sub_mem hT hU)
  rw [map_sub, ← h, add_sub_cancel_right]

theorem eval_shiftedX_eq_finsum (l : SampleDomain) (h0 : l ≠ 0) (h1 : l ≠ 1)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C]
    (S : ((legendreCurveAt l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ quarterMin l L T) :
    RatFunc.eval (algebraMap SampleDomain L) (pointX2 S) (translationSum l C) =
      ∑ᶠ T ∈ (C : Set (legendreCurveAt l).toAffine.Point), pointX2 (S + quarterMin l L T) -
        ∑ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset, algebraMap SampleDomain L (pointX2 T) := by
  rw [CyclicIsogenyBounds.V.shiftedX_translation_sum_proof SampleDomain l h0 h1 C L S hSC, finsum_eq_zero_add_sum l C (fun T => pointX2 (S + quarterMin l L T)),
    finsum_mem_eq_finite_toFinset_sum _ (nonzeroSubgroupPoints_finite l C), Finset.sum_sub_distrib]
  simp only [map_zero, add_zero]
  ring

end

end CyclicIsogenyBounds.V.ShiftedXTranslationSums

namespace CyclicIsogenyBounds.V

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.V.ShiftedXTranslationSums

theorem translation_invariance_proof : SubgroupTranslationInvariance := by
  intro SampleDomain _ _ _ l h0 h1 C _ L _ _ _ S hSC U hU
  have hSubsetAux2 := translate_avoids_subgroup l C S hSC U hU
  have hSumPoints : ∀ {M : Type} [AddCommMonoid M] (g : ((legendreCurveAt l).toAffine⁄L).Point → M),
      ∑ᶠ T ∈ (C : Set (legendreCurveAt l).toAffine.Point), g (S + quarterMin l L U + quarterMin l L T) =
        ∑ᶠ T ∈ (C : Set (legendreCurveAt l).toAffine.Point), g (S + quarterMin l L T) := by
    intro M _ g
    have := finsum_translate l C U hU (fun T => g (S + quarterMin l L T))
    simp only [map_add, ← add_assoc] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [eval_shiftedX_eq_finsum l h0 h1 C _ hSubsetAux2, eval_shiftedX_eq_finsum l h0 h1 C _ hSC,
      hSumPoints (fun P => pointX2 P)]
  · rw [shiftedX_derivative_translation_sum_proof SampleDomain l h0 h1 C L _ hSubsetAux2, shiftedX_derivative_translation_sum_proof SampleDomain l h0 h1 C L _ hSC, hSumPoints (fun P => hInvLogMulLe P)]

end CyclicIsogenyBounds.V
