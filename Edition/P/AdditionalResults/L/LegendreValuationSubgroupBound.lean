/- Reading edition
Constructs the subgroup consisting of zero and points with unit x-coordinate, then counts
valuation levels using cosets and coefficient divisibility to bound the original subgroup
size.
-/

import Mathlib
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.L.LegendrePointCoordinateIdentities
import P.AdditionalResults.L.LegendreTorsionValuationEstimate
import P.AdditionalResults.V.ValuationsOfElementarySymmetricSums

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CyclicIsogenyBounds.C.Reduction17
open Polynomial WeierstrassCurve.Affine


variable {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain]

theorem eq_top_or_exists_coe (a : WithTop ℤ) : a = ⊤ ∨ ∃ n : ℤ, a = (n : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem first_two_eq_zero_of_sum_eq_zero {a b c : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 := by
  rcases eq_top_or_exists_coe a with rfl | ⟨a, rfl⟩
  · simp at h
  rcases eq_top_or_exists_coe b with rfl | ⟨b, rfl⟩
  · simp at h
  rcases eq_top_or_exists_coe c with rfl | ⟨c, rfl⟩
  · simp at h
  have h' : a + b + c = 0 := by exact_mod_cast h
  have ha' : 0 ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast hb
  have hc' : 0 ≤ c := by exact_mod_cast hc
  constructor
  · have : a = 0 := by omega
    simp [this]
  · have : b = 0 := by omega
    simp [this]

theorem addValuation_natCast_nonneg (w : AddValuation SampleDomain (WithTop ℤ)) (n : ℕ) : 0 ≤ w (n : SampleDomain) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact AddValuation.map_le_add w ih (by simp)

theorem point_x_neg {l : SampleDomain} (P : (legendreCurveAt l).toAffine.Point) : pointX2 (-P) = pointX2 P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem point_x_zero2 {l : SampleDomain} : pointX2 (0 : (legendreCurveAt l).toAffine.Point) = 0 := rfl

theorem eq_zero_x_point_of_x_eq_zero {l : SampleDomain} (hl : l ≠ 0) (P : (legendreCurveAt l).toAffine.Point) (hP : P ≠ 0)
    (hx : pointX2 P = 0) : P = legendreAffineOrigin l hl := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    simp only [pointX2] at hx
    subst hx
    have heq := h.1
    rw [equation_iff] at heq
    simp [legendreCurveAt] at heq
    subst heq
    rfl

theorem neg_originPoint {l : SampleDomain} (hl : l ≠ 0) : -(legendreAffineOrigin l hl) = legendreAffineOrigin l hl := by
  unfold legendreAffineOrigin
  rw [Point.neg_some]
  simp [negY, legendreCurveAt]

theorem two_smul_zero_x_point {l : SampleDomain} (hl : l ≠ 0) : 2 • (legendreAffineOrigin l hl) = 0 := by
  calc 2 • (legendreAffineOrigin l hl) = legendreAffineOrigin l hl + legendreAffineOrigin l hl := two_nsmul _
    _ = legendreAffineOrigin l hl + -(legendreAffineOrigin l hl) := by rw [neg_originPoint]
    _ = 0 := add_neg_cancel _

theorem point_x_zero_x_point {l : SampleDomain} (hl : l ≠ 0) : pointX2 (legendreAffineOrigin l hl) = 0 := rfl

theorem valuation_pointX_nonneg_of_torsion (hPointInput2 : torsionXValuationBound) {l : SampleDomain} (hl : l ≠ 0) (hNeZero33 : l ≠ 1) (w : AddValuation SampleDomain (WithTop ℤ))
    (hwl : 0 < w l) (n : ℕ) (hn : 0 < n) (hwn : w (n : SampleDomain) = 0)
    (T : (legendreCurveAt l).toAffine.Point) (hT : n • T = 0) (hTNeZero5 : T ≠ 0) : 0 ≤ w (pointX2 T) := by
  have h := hPointInput2 SampleDomain (Multiplicative (WithTop ℤ)ᵒᵈ) (AddValuation.toValuation w) l hl hNeZero33 T n hn hT hTNeZero5
  have e1 : ∀ x, AddValuation.toValuation w x = Multiplicative.ofAdd (OrderDual.toDual (w x)) :=
    fun x => rfl
  rw [e1, e1, e1, hwn] at h
  have h1 : Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) = 1 := rfl
  rw [h1, one_pow, mul_one] at h
  have h2 : Multiplicative.ofAdd (OrderDual.toDual (w l)) ≤ 1 := by
    rw [← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]
    exact hwl.le
  rw [max_eq_left h2, ← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual] at h
  exact h

theorem coe_add_le_add {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ X + Y := by
  rw [WithTop.coe_add]; exact add_le_add h1 h2

theorem coe_add_one_le_of_lt {t : ℤ} {X : WithTop ℤ} (h : (t : WithTop ℤ) < X) : ((t + 1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases eq_top_or_exists_coe X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have : t < m := by exact_mod_cast h
    exact_mod_cast (by omega : t + 1 ≤ m)

theorem one_le_of_nonneg_ne_zero {X : WithTop ℤ} (h0 : 0 ≤ X) (h1 : X ≠ 0) : ((1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases eq_top_or_exists_coe X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have a : 0 ≤ m := by exact_mod_cast h0
    have b : m ≠ 0 := fun h => h1 (by rw [h]; rfl)
    exact_mod_cast (by omega : 1 ≤ m)

theorem eq_lower_of_sum_eq_twice {t : ℤ} {X Y : WithTop ℤ} (h1 : (t : WithTop ℤ) ≤ X) (h2 : (t : WithTop ℤ) ≤ Y)
    (h : X + Y = ((2 * t : ℤ) : WithTop ℤ)) : X = t := by
  rcases eq_top_or_exists_coe X with rfl | ⟨a, rfl⟩
  · exact absurd (h.symm.trans (top_add Y)) WithTop.coe_ne_top
  rcases eq_top_or_exists_coe Y with rfl | ⟨b, rfl⟩
  · exact absurd (h.symm.trans (add_top _)) WithTop.coe_ne_top
  have h' : a + b = 2 * t := by exact_mod_cast h
  have hTLeA2 : t ≤ a := by exact_mod_cast h1
  have h2' : t ≤ b := by exact_mod_cast h2
  have : a = t := by omega
  rw [this]

structure AdmissibleSetup (l : SampleDomain) (w : AddValuation SampleDomain (WithTop ℤ)) (n : ℕ) : Prop where
  hl : l ≠ 0
  hNeZero33 : l ≠ 1
  hPointInput2 : torsionXValuationBound
  hwl : 0 < w l
  hn : 0 < n
  hwn : w (n : SampleDomain) = 0
  hValTwo4 : w (2 : SampleDomain) = 0
  he0 : n • legendreAffineOrigin l hl = 0

section Main
variable {l : SampleDomain} {w : AddValuation SampleDomain (WithTop ℤ)} {n : ℕ}

theorem AdmissibleSetup.valuation_pointX_nonneg (hS : AdmissibleSetup l w n) {P : (legendreCurveAt l).toAffine.Point} (hP : n • P = 0)
    (hP0 : P ≠ 0) : 0 ≤ w (pointX2 P) :=
  valuation_pointX_nonneg_of_torsion hS.hPointInput2 hS.hl hS.hNeZero33 w hS.hwl n hS.hn hS.hwn P hP hP0

theorem AdmissibleSetup.hScaleLe4 (hS : AdmissibleSetup l w n) : w (4 : SampleDomain) = 0 := by
  have : (4 : SampleDomain) = 2 * 2 := by norm_num
  rw [this, AddValuation.map_mul, hS.hValTwo4, add_zero]

theorem AdmissibleSetup.valuation_quadratic_coeff_eq_zero (hS : AdmissibleSetup l w n) : w (legendreA2Coeff l) = 0 := by
  have h : w (1 + l) = 0 := by
    rw [AddValuation.map_add_eq_of_lt_left w (by rw [AddValuation.map_one]; exact hS.hwl),
      AddValuation.map_one]
  rw [legendreA2Coeff, AddValuation.map_neg, h]

theorem valuation_sub_lambda_of_lt {x : SampleDomain} (hx : w x < w l) : w (x - l) = w x := by
  rw [sub_eq_add_neg]
  exact AddValuation.map_add_eq_of_lt_left w (by rwa [AddValuation.map_neg])

theorem AdmissibleSetup.point_ne_zero_of_finite_x_val (hS : AdmissibleSetup l w n) {P : (legendreCurveAt l).toAffine.Point} {t : ℤ}
    (h : w (pointX2 P) = (t : WithTop ℤ)) : P ≠ 0 := by
  rintro rfl
  rw [point_x_zero2, AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

theorem unit_x_add_sub_of_ne_pm (hS : AdmissibleSetup l w n) {P Q : (legendreCurveAt l).toAffine.Point} (hP : n • P = 0)
    (hQ : n • Q = 0) (hP0 : P ≠ 0) (hQNeZero7 : Q ≠ 0) (hwP : w (pointX2 P) = 0) (hValQ : w (pointX2 Q) = 0)
    (hPQ : P ≠ Q) (hNeNeg : P ≠ -Q) : w (pointX2 (P + Q)) = 0 ∧ w (pointX2 (P - Q)) = 0 := by
  have h := (legendre_add_sub_identities SampleDomain l hS.hl hS.hNeZero33 P Q hP0 hQNeZero7 hPQ hNeNeg).1
  have hs : 0 ≤ w (pointX2 P - pointX2 Q) := AddValuation.map_le_sub w (by rw [hwP]) (by rw [hValQ])
  have hpq : w (pointX2 P * pointX2 Q) = 0 := by rw [AddValuation.map_mul, hwP, hValQ, add_zero]
  have hr : w (pointX2 P * pointX2 Q - l) = 0 := by
    rw [valuation_sub_lambda_of_lt (by rw [hpq]; exact hS.hwl), hpq]
  have h2 := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hr,
    smul_zero] at h2
  have hA : P + Q ≠ 0 := fun h0 => hNeNeg (eq_neg_of_add_eq_zero_left h0)
  have hB : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  exact first_two_eq_zero_of_sum_eq_zero (hS.valuation_pointX_nonneg (by rw [nsmul_add, hP, hQ, add_zero]) hA)
    (hS.valuation_pointX_nonneg (by rw [nsmul_sub, hP, hQ, sub_zero]) hB) (nsmul_nonneg hs 2) h2

theorem unit_x_double_of_ne_zero (hS : AdmissibleSetup l w n) {P : (legendreCurveAt l).toAffine.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (hTwoPNeZero : 2 • P ≠ 0) (hwP : w (pointX2 P) = 0) : w (pointX2 (2 • P)) = 0 := by
  obtain ⟨hf, hx⟩ := legendre_doubling_formula SampleDomain l hS.hl hS.hNeZero33 P hP0 hTwoPNeZero
  have hfe : (f l).eval (pointX2 P) = pointX2 P * (pointX2 P - 1) * (pointX2 P - l) := by simp [f]
  have h4 : (4 : SampleDomain) * (f l).eval (pointX2 P) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hx2 : pointX2 (2 • P) * (4 * (f l).eval (pointX2 P)) = (pointX2 P ^ 2 - l) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ h4]
  have hpq : w (pointX2 P ^ 2) = 0 := by rw [AddValuation.map_pow, hwP, smul_zero]
  have hr : w (pointX2 P ^ 2 - l) = 0 := by rw [valuation_sub_lambda_of_lt (by rw [hpq]; exact hS.hwl), hpq]
  have hxl : w (pointX2 P - l) = 0 := by rw [valuation_sub_lambda_of_lt (by rw [hwP]; exact hS.hwl), hwP]
  have hx1 : 0 ≤ w (pointX2 P - 1) :=
    AddValuation.map_le_sub w (by rw [hwP]) (by rw [AddValuation.map_one])
  have hValNonneg : 0 ≤ w (4 * (f l).eval (pointX2 P)) := by
    rw [hfe, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.hScaleLe4, hwP, hxl]
    simpa using hx1
  have h2 := congrArg w hx2
  rw [AddValuation.map_mul, AddValuation.map_pow, hr, smul_zero] at h2
  have h3 : w (pointX2 (2 • P)) + w (4 * (f l).eval (pointX2 P)) + 0 = 0 := by rw [add_zero]; exact h2
  exact (first_two_eq_zero_of_sum_eq_zero (hS.valuation_pointX_nonneg (by rw [smul_comm, hP, smul_zero]) hTwoPNeZero) hValNonneg le_rfl h3).1

def IsTorsionUnitX (n : ℕ) (w : AddValuation SampleDomain (WithTop ℤ)) (P : (legendreCurveAt l).toAffine.Point) : Prop :=
  n • P = 0 ∧ (P = 0 ∨ w (pointX2 P) = 0)

theorem isTorsionUnitX_neg {P : (legendreCurveAt l).toAffine.Point} (hP : IsTorsionUnitX n w P) : IsTorsionUnitX n w (-P) :=
  ⟨by rw [smul_neg, hP.1, neg_zero],
    hP.2.imp (fun h => by rw [h, neg_zero]) (fun h => by rw [point_x_neg]; exact h)⟩

theorem isTorsionUnitX_add (hS : AdmissibleSetup l w n) {P Q : (legendreCurveAt l).toAffine.Point} (hP : IsTorsionUnitX n w P)
    (hQ : IsTorsionUnitX n w Q) : IsTorsionUnitX n w (P + Q) := by
  refine ⟨by rw [nsmul_add, hP.1, hQ.1, add_zero], ?_⟩
  by_cases hs : P + Q = 0
  · exact Or.inl hs
  right
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add]; exact hQ.2.resolve_left (by rintro rfl; exact hs (add_zero _))
  by_cases hQNeZero7 : Q = 0
  · subst hQNeZero7; rw [add_zero]; exact hP.2.resolve_left hP0
  have hwP := hP.2.resolve_left hP0
  have hValQ := hQ.2.resolve_left hQNeZero7
  by_cases hPQ : P = Q
  · subst hPQ
    rw [← two_nsmul]
    exact unit_x_double_of_ne_zero hS hP.1 hP0 (by rwa [two_nsmul]) hwP
  · exact (unit_x_add_sub_of_ne_pm hS hP.1 hQ.1 hP0 hQNeZero7 hwP hValQ hPQ
      (fun h => hs (by rw [h, neg_add_cancel]))).1

def ArithmeticComputability (hS : AdmissibleSetup l w n) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) (hC : ∀ T ∈ C, n • T = 0) :
    AddSubgroup (legendreCurveAt l).toAffine.Point where
  carrier := {T | T ∈ C ∧ (T = 0 ∨ w (pointX2 T) = 0)}
  zero_mem' := ⟨C.zero_mem, Or.inl rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨C.add_mem ha.1 hb.1, (isTorsionUnitX_add hS ⟨hC a ha.1, ha.2⟩ ⟨hC b hb.1, hb.2⟩).2⟩
  neg_mem' := fun {a} ha => ⟨C.neg_mem ha.1, (isTorsionUnitX_neg ⟨hC a ha.1, ha.2⟩).2⟩

theorem mem_unit_x_subgroup_iff (hS : AdmissibleSetup l w n) (C : AddSubgroup (legendreCurveAt l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) (T : (legendreCurveAt l).toAffine.Point) :
    T ∈ ArithmeticComputability hS C hC ↔ T ∈ C ∧ (T = 0 ∨ w (pointX2 T) = 0) := Iff.rfl

theorem unit_x_or_zero_of_translate_high (hS : AdmissibleSetup l w n) {T : (legendreCurveAt l).toAffine.Point} (hT : n • T = 0) (hTNeZero5 : T ≠ 0)
    (hValLe16 : w l ≤ w (pointX2 T)) : IsTorsionUnitX n w (T + legendreAffineOrigin l hS.hl) := by
  have hNSmulZero : n • (T + legendreAffineOrigin l hS.hl) = 0 := by rw [nsmul_add, hT, hS.he0, add_zero]
  refine ⟨hNSmulZero, ?_⟩
  by_cases he : T = legendreAffineOrigin l hS.hl
  · left; rw [he, ← two_nsmul, two_smul_zero_x_point]
  right
  have hx0 : pointX2 T ≠ 0 := fun h => he (eq_zero_x_point_of_x_eq_zero hS.hl T hTNeZero5 h)
  have hNonzero : T + legendreAffineOrigin l hS.hl ≠ 0 := by
    intro h; apply he; rw [← neg_originPoint hS.hl]; exact eq_neg_of_add_eq_zero_left h
  have h1 := hS.valuation_pointX_nonneg hNSmulZero hNonzero
  rw [legendre_two_torsion_translation SampleDomain l hS.hl hS.hNeZero33 T hTNeZero5 he] at h1 ⊢
  rw [AddValuation.map_div] at h1 ⊢
  have hValNeTop : w (pointX2 T) ≠ ⊤ := by rwa [ne_eq, AddValuation.top_iff]
  have hValLNeTop : w l ≠ ⊤ := by rw [ne_eq, AddValuation.top_iff]; exact hS.hl
  rcases eq_top_or_exists_coe (w l) with h | ⟨a, ha⟩
  · exact absurd h hValLNeTop
  rcases eq_top_or_exists_coe (w (pointX2 T)) with h | ⟨b, hb⟩
  · exact absurd h hValNeTop
  rw [ha, hb] at h1 hValLe16 ⊢
  have hsub : ((a : WithTop ℤ) - (b : WithTop ℤ)) = ((a - b : ℤ) : WithTop ℤ) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [hsub] at h1 ⊢
  have hTLeA2 : 0 ≤ a - b := by exact_mod_cast h1
  have h2' : a ≤ b := by exact_mod_cast hValLe16
  have : a - b = 0 := by omega
  rw [this]; rfl

theorem sub_mem_unit_x_of_high_val (hS : AdmissibleSetup l w n) (C : AddSubgroup (legendreCurveAt l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {T T' : (legendreCurveAt l).toAffine.Point} (hT : T ∈ C) (hT' : T' ∈ C)
    (hTNeZero5 : T ≠ 0) (hTPrimeAux : T' ≠ 0) (hw : w l ≤ w (pointX2 T)) (hw' : w l ≤ w (pointX2 T')) :
    T - T' ∈ ArithmeticComputability hS C hC := by
  have hu := isTorsionUnitX_add hS (unit_x_or_zero_of_translate_high hS (hC T hT) hTNeZero5 hw) (isTorsionUnitX_neg (unit_x_or_zero_of_translate_high hS (hC T' hT') hTPrimeAux hw'))
  have he : T + legendreAffineOrigin l hS.hl + -(T' + legendreAffineOrigin l hS.hl) = T - T' := by abel
  rw [he] at hu
  exact ⟨C.sub_mem hT hT', hu.2⟩

theorem sub_or_add_mem_of_eq_middle_val (hS : AdmissibleSetup l w n) (C : AddSubgroup (legendreCurveAt l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {S T : (legendreCurveAt l).toAffine.Point} (hSC : S ∈ C) (hTMem14 : T ∈ C) (t : ℤ)
    (hPos12 : 0 < t) (hTLtVal : (t : WithTop ℤ) < w l) (hValS3 : w (pointX2 S) = t) (hValT3 : w (pointX2 T) = t) :
    S - T ∈ ArithmeticComputability hS C hC ∨ S + T ∈ ArithmeticComputability hS C hC := by
  by_cases h1 : S = T
  · left; rw [h1, sub_self]; exact (ArithmeticComputability hS C hC).zero_mem
  by_cases h2 : S = -T
  · right; rw [h2, neg_add_cancel]; exact (ArithmeticComputability hS C hC).zero_mem
  have hS0 : S ≠ 0 := hS.point_ne_zero_of_finite_x_val hValS3
  have hTNeZero5 : T ≠ 0 := hS.point_ne_zero_of_finite_x_val hValT3
  have h := (legendre_add_sub_identities SampleDomain l hS.hl hS.hNeZero33 S T hS0 hTNeZero5 h1 h2).2
  have hb : w (4 * legendreA2Coeff l * pointX2 S * pointX2 T) = ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.hScaleLe4, hS.valuation_quadratic_coeff_eq_zero, hValS3, hValT3,
      zero_add, zero_add, ← WithTop.coe_add]
    congr 1; ring
  have e1 : (t : WithTop ℤ) ≤ w (pointX2 S + pointX2 T) := AddValuation.map_le_add w hValS3.ge hValT3.ge
  have e2 : ((t + 1 : ℤ) : WithTop ℤ) ≤ w (pointX2 S * pointX2 T + l) := by
    apply AddValuation.map_le_add w
    · rw [AddValuation.map_mul, hValS3, hValT3, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · exact coe_add_one_le_of_lt hTLtVal
  have ha : ((2 * t + 1 : ℤ) : WithTop ℤ) ≤ w (2 * (pointX2 S + pointX2 T) * (pointX2 S * pointX2 T + l)) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, hS.hValTwo4, zero_add]
    calc ((2 * t + 1 : ℤ) : WithTop ℤ) = ((t + (t + 1) : ℤ) : WithTop ℤ) := by congr 1; ring
      _ ≤ _ := coe_add_le_add e1 e2
  have hR : w (2 * (pointX2 S + pointX2 T) * (pointX2 S * pointX2 T + l) + 4 * legendreA2Coeff l * pointX2 S * pointX2 T) =
      ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_add_eq_of_lt_right w (by
      rw [hb]; exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * t < 2 * t + 1)) ha), hb]
  rw [← h, AddValuation.map_mul, AddValuation.map_pow] at hR
  have hs : (t : WithTop ℤ) ≤ w (pointX2 S - pointX2 T) := AddValuation.map_le_sub w hValS3.ge hValT3.ge
  have hA : S + T ≠ 0 := fun h0 => h2 (eq_neg_of_add_eq_zero_left h0)
  have hB : S - T ≠ 0 := sub_ne_zero.mpr h1
  by_contra hcon
  rw [not_or] at hcon
  have hp : ((1 : ℤ) : WithTop ℤ) ≤ w (pointX2 (S + T)) :=
    one_le_of_nonneg_ne_zero (hS.valuation_pointX_nonneg (by rw [nsmul_add, hC S hSC, hC T hTMem14, add_zero]) hA)
      (fun h0 => hcon.2 ⟨C.add_mem hSC hTMem14, Or.inr h0⟩)
  have hm : ((1 : ℤ) : WithTop ℤ) ≤ w (pointX2 (S - T)) :=
    one_le_of_nonneg_ne_zero (hS.valuation_pointX_nonneg (by rw [nsmul_sub, hC S hSC, hC T hTMem14, sub_zero]) hB)
      (fun h0 => hcon.1 ⟨C.sub_mem hSC hTMem14, Or.inr h0⟩)
  have hsum : ((1 : ℤ) : WithTop ℤ) ≤ w (pointX2 (S + T) + pointX2 (S - T)) := AddValuation.map_le_add w hp hm
  have h2s : ((t + t : ℤ) : WithTop ℤ) ≤ 2 • w (pointX2 S - pointX2 T) := by
    rw [two_nsmul]; exact coe_add_le_add hs hs
  have := coe_add_le_add hsum h2s
  rw [hR] at this
  have : 1 + (t + t) ≤ 2 * t := by exact_mod_cast this
  omega

theorem add_sub_val_sum_of_unit_x (hS : AdmissibleSetup l w n) {T1 S : (legendreCurveAt l).toAffine.Point} (hS0 : S ≠ 0)
    (hValS3 : w (pointX2 S) = 0) (t1 : ℤ) (hPos12 : 0 < t1) (hTLtVal : (t1 : WithTop ℤ) < w l)
    (hValT3 : w (pointX2 T1) = t1) :
    w (pointX2 (T1 + S)) + w (pointX2 (T1 - S)) = ((2 * t1 : ℤ) : WithTop ℤ) := by
  have hTNeZero5 : T1 ≠ 0 := hS.point_ne_zero_of_finite_x_val hValT3
  have hNonzero : t1 ≠ 0 := by omega
  have h1 : T1 ≠ S := by
    rintro rfl; rw [hValS3] at hValT3; exact hNonzero (by exact_mod_cast hValT3.symm)
  have h2 : T1 ≠ -S := by
    rintro rfl; rw [point_x_neg, hValS3] at hValT3; exact hNonzero (by exact_mod_cast hValT3.symm)
  have h := (legendre_add_sub_identities SampleDomain l hS.hl hS.hNeZero33 T1 S hTNeZero5 hS0 h1 h2).1
  have hd : w (pointX2 T1 - pointX2 S) = 0 := by
    rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_right w (by
      rw [AddValuation.map_neg, hValS3, hValT3]; exact_mod_cast hPos12), AddValuation.map_neg, hValS3]
  have hp : w (pointX2 T1 * pointX2 S) = t1 := by rw [AddValuation.map_mul, hValT3, hValS3, add_zero]
  have hr : w (pointX2 T1 * pointX2 S - l) = t1 := by rw [valuation_sub_lambda_of_lt (by rw [hp]; exact hTLtVal), hp]
  have h2' := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hd, hr,
    smul_zero, add_zero] at h2'
  rw [h2', two_nsmul, ← WithTop.coe_add]; congr 1; ring

theorem middle_val_add_unit_x_subgroup (hS : AdmissibleSetup l w n) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) {T : (legendreCurveAt l).toAffine.Point} (hTMem14 : T ∈ C) (t : ℤ) (hPos12 : 0 < t)
    (hTLtVal : (t : WithTop ℤ) < w l) (hValT3 : w (pointX2 T) = t) {S' : (legendreCurveAt l).toAffine.Point}
    (hS' : S' ∈ ArithmeticComputability hS C hC) : w (pointX2 (T + S')) = t := by
  have hfin : (ArithmeticComputability hS C hC : Set (legendreCurveAt l).toAffine.Point).Finite :=
    (Set.toFinite (C : Set (legendreCurveAt l).toAffine.Point)).subset (fun x hx => hx.1)
  obtain ⟨S1, hS1, hMin⟩ := Set.exists_min_image _ (fun S => w (pointX2 (T + S))) hfin
    ⟨0, (ArithmeticComputability hS C hC).zero_mem⟩
  have hAddMem3 : T + S1 ∈ C := C.add_mem hTMem14 hS1.1
  have hle : w (pointX2 (T + S1)) ≤ t := by
    have := hMin 0 (ArithmeticComputability hS C hC).zero_mem; rwa [add_zero, hValT3] at this
  have hNotMem : T + S1 ∉ ArithmeticComputability hS C hC := by
    intro h
    have h' : T ∈ ArithmeticComputability hS C hC := by
      have := (ArithmeticComputability hS C hC).sub_mem h hS1; rwa [add_sub_cancel_right] at this
    rcases h'.2 with h0 | h0
    · exact hS.point_ne_zero_of_finite_x_val hValT3 h0
    · rw [hValT3] at h0; exact (by omega : t ≠ 0) (by exact_mod_cast h0)
  have hSumNeZero : T + S1 ≠ 0 := fun h => hNotMem (h ▸ (ArithmeticComputability hS C hC).zero_mem)
  have hnn : 0 ≤ w (pointX2 (T + S1)) := hS.valuation_pointX_nonneg (hC _ hAddMem3) hSumNeZero
  have hNonzero : w (pointX2 (T + S1)) ≠ 0 := fun h => hNotMem ⟨hAddMem3, Or.inr h⟩
  rcases eq_top_or_exists_coe (w (pointX2 (T + S1))) with h | ⟨t1, mem_one_of_forall_height_one_localization⟩
  · rw [h] at hle; exact absurd hle (by simp)
  rw [mem_one_of_forall_height_one_localization] at hle hnn hNonzero
  have hT1Le2 : t1 ≤ t := by exact_mod_cast hle
  have hT1Pos : 0 < t1 := by
    have a : 0 ≤ t1 := by exact_mod_cast hnn
    have b : t1 ≠ 0 := fun h => hNonzero (by rw [h]; rfl)
    omega
  have hT1LtVal : (t1 : WithTop ℤ) < w l := lt_of_le_of_lt hle hTLtVal
  have key : ∀ S ∈ ArithmeticComputability hS C hC, w (pointX2 (T + S1 + S)) = t1 := by
    intro S hSMem
    by_cases hS0 : S = 0
    · rw [hS0, add_zero, mem_one_of_forall_height_one_localization]
    have hp := add_sub_val_sum_of_unit_x hS hS0 (hSMem.2.resolve_left hS0) t1 hT1Pos hT1LtVal mem_one_of_forall_height_one_localization
    have a1 : w (pointX2 (T + S1)) ≤ w (pointX2 (T + S1 + S)) := by
      have := hMin (S1 + S) ((ArithmeticComputability hS C hC).add_mem hS1 hSMem); rwa [← add_assoc] at this
    have a2 : w (pointX2 (T + S1)) ≤ w (pointX2 (T + S1 - S)) := by
      have := hMin (S1 - S) ((ArithmeticComputability hS C hC).sub_mem hS1 hSMem); rwa [← add_sub_assoc] at this
    rw [mem_one_of_forall_height_one_localization] at a1 a2
    exact eq_lower_of_sum_eq_twice a1 a2 hp
  have hValEq : w (pointX2 T) = t1 := by
    have := key (-S1) ((ArithmeticComputability hS C hC).neg_mem hS1); rwa [add_neg_cancel_right] at this
  have := key (S' - S1) ((ArithmeticComputability hS C hC).sub_mem hS' hS1)
  rw [show T + S1 + (S' - S1) = T + S' by abel] at this
  rw [this]; rw [hValT3] at hValEq; exact hValEq.symm

end Main

section Count
variable {l : SampleDomain} {w : AddValuation SampleDomain (WithTop ℤ)}

def val (w : AddValuation SampleDomain (WithTop ℤ)) (T : (legendreCurveAt l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (pointX2 T))

theorem coe_untopD_of_ne_top {X : WithTop ℤ} (h : X ≠ ⊤) : ((WithTop.untopD 0 X : ℤ) : WithTop ℤ) = X := by
  rcases eq_top_or_exists_coe X with rfl | ⟨m, rfl⟩
  · exact absurd rfl h
  · rw [WithTop.untopD_coe]

theorem le_and_le_pred_iff_le_pred (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X ≤ ((t - 1 : ℤ) : WithTop ℤ) := by
  rcases eq_top_or_exists_coe X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

theorem le_and_not_le_pred_iff_eq (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ ¬ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X = (t : WithTop ℤ) := by
  rcases eq_top_or_exists_coe X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_eq_coe]; omega

theorem sum_val_le_eq_prev_add_level (smallCols : Finset (legendreCurveAt l).toAffine.Point) (t : ℤ) :
    ∑ T ∈ smallCols.filter (fun T => w (pointX2 T) ≤ (t : WithTop ℤ)), val w T =
      ∑ T ∈ smallCols.filter (fun T => w (pointX2 T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), val w T +
        ((smallCols.filter (fun T => w (pointX2 T) = (t : WithTop ℤ))).card : ℤ) * t := by
  rw [← Finset.sum_filter_add_sum_filter_not (smallCols.filter (fun T => w (pointX2 T) ≤ (t : WithTop ℤ)))
    (fun T => w (pointX2 T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), Finset.filter_filter, Finset.filter_filter]
  rw [Finset.filter_congr (fun T _ => le_and_le_pred_iff_le_pred (w (pointX2 T)) t),
    Finset.filter_congr (fun T _ => le_and_not_le_pred_iff_eq (w (pointX2 T)) t)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => t), Finset.sum_const, nsmul_eq_mul]
  intro T hT
  rw [val, (Finset.mem_filter.1 hT).2, WithTop.untopD_coe]

theorem esymm_mem_of_prod_coeff_mem (K0 : Subfield SampleDomain) (s : Multiset SampleDomain)
    (h : ∀ i, ((s.map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (m : ℕ)
    (hm : m ≤ Multiset.card s) : s.esymm m ∈ K0 := by
  have h1 := Multiset.prod_X_sub_C_coeff s (k := Multiset.card s - m) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hm] at h1
  have h2 : s.esymm m = (-1) ^ m *
      ((s.map fun x => X - Polynomial.C x).prod).coeff (Multiset.card s - m) := by
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [h2]
  exact K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) _) (h _)

theorem subgroup_poly_eq_multiset_prod (C : AddSubgroup (legendreCurveAt l).toAffine.Point) (smallCols : Finset (legendreCurveAt l).toAffine.Point)
    (hCs : (smallCols : Set (legendreCurveAt l).toAffine.Point) = nonzeroSubgroupPoints l C) :
    subgroupXProduct l C = ((smallCols.val.map pointX2).map fun x => X - Polynomial.C x).prod := by
  rw [subgroupXProduct, ← hCs, finprod_mem_coe_finset, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

theorem dvd_sum_val_of_coeffs_mem (K0 : Subfield SampleDomain) (e : ℕ)
    (hK : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (smallCols : Finset (legendreCurveAt l).toAffine.Point)
    (hCoeffExpand : ∀ i, (((smallCols.val.map pointX2).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (u : ℤ) :
    (e : ℤ) ∣ ∑ T ∈ smallCols.filter (fun T => w (pointX2 T) ≤ (u : WithTop ℤ)), val w T := by
  have key : ∀ m, m ≤ Multiset.card (smallCols.val.map pointX2) → ∀ z : ℤ,
      w ((smallCols.val.map pointX2).esymm m) = (z : WithTop ℤ) → (e : ℤ) ∣ z := by
    intro m hm z hz
    have hEsymmMem := esymm_mem_of_prod_coeff_mem K0 _ hCoeffExpand m hm
    have hNonzero : (smallCols.val.map pointX2).esymm m ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hz; exact WithTop.top_ne_coe hz
    obtain ⟨k, hk⟩ := hK _ hEsymmMem hNonzero
    rw [hk] at hz
    exact ⟨k, (WithTop.coe_eq_coe.1 hz).symm⟩
  have hG := CyclicIsogenyBounds.G.esymm_valuation_eq_filtered_sum SampleDomain w (smallCols.val.map pointX2) (u : WithTop ℤ)
  refine key _ (Multiset.card_le_card (Multiset.filter_le _ _)) _ (hG.trans ?_)
  rw [Multiset.filter_map, Multiset.map_map,
    Multiset.filter_congr (p := (fun x => w x ≤ (u : WithTop ℤ)) ∘ pointX2)
      (q := fun T => w (pointX2 T) ≤ (u : WithTop ℤ)) (fun _ _ => Iff.rfl)]
  rw [WithTop.coe_sum, Finset.sum_eq_multiset_sum, Finset.filter_val]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro T hT
  have h2 := (Multiset.mem_filter.1 hT).2
  simp only [Function.comp, val]
  exact (coe_untopD_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top h2)).symm

end Count

section OrderedLevels
variable {l : SampleDomain} {w : AddValuation SampleDomain (WithTop ℤ)} {n : ℕ}

theorem middle_level_card_eq_one_or_two_cosets (hS : AdmissibleSetup l w n) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) (smallCols : Finset (legendreCurveAt l).toAffine.Point)
    (hCs : ∀ T, T ∈ smallCols ↔ T ∈ C ∧ T ≠ 0) (candidateFinset : Finset (legendreCurveAt l).toAffine.Point)
    (hMemCandidates : ∀ T, T ∈ candidateFinset ↔ T ∈ ArithmeticComputability hS C hC) {ten_pow_eight_le_T : (legendreCurveAt l).toAffine.Point} (hTNeZero5 : ten_pow_eight_le_T ∈ C) (t : ℤ)
    (hPos12 : 0 < t) (hTLtVal : (t : WithTop ℤ) < w l) (hCond : w (pointX2 ten_pow_eight_le_T) = t) :
    (smallCols.filter (fun T => w (pointX2 T) = (t : WithTop ℤ))).card = candidateFinset.card ∨
      (smallCols.filter (fun T => w (pointX2 T) = (t : WithTop ℤ))).card = 2 * candidateFinset.card := by
  classical
  have hCardTranslate : (candidateFinset.image (fun S => ten_pow_eight_le_T + S)).card = candidateFinset.card :=
    Finset.card_image_of_injective _ (add_right_injective ten_pow_eight_le_T)
  have hCardTranslateNeg : (candidateFinset.image (fun S => -ten_pow_eight_le_T + S)).card = candidateFinset.card :=
    Finset.card_image_of_injective _ (add_right_injective (-ten_pow_eight_le_T))
  have hwn : w (pointX2 (-ten_pow_eight_le_T)) = t := by rw [point_x_neg]; exact hCond
  have hL : smallCols.filter (fun T => w (pointX2 T) = (t : WithTop ℤ)) =
      candidateFinset.image (fun S => ten_pow_eight_le_T + S) ∪ candidateFinset.image (fun S => -ten_pow_eight_le_T + S) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hCs, hMemCandidates]
    constructor
    · rintro ⟨⟨hTMem14, _⟩, hValT3⟩
      rcases sub_or_add_mem_of_eq_middle_val hS C hC hTMem14 hTNeZero5 t hPos12 hTLtVal hValT3 hCond with h | h
      · left; exact ⟨T - ten_pow_eight_le_T, h, by abel⟩
      · right; exact ⟨T + ten_pow_eight_le_T, h, by abel⟩
    · rintro (⟨S, hS', rfl⟩ | ⟨S, hS', rfl⟩)
      · have hw := middle_val_add_unit_x_subgroup hS C hC hTNeZero5 t hPos12 hTLtVal hCond hS'
        exact ⟨⟨C.add_mem hTNeZero5 hS'.1, hS.point_ne_zero_of_finite_x_val hw⟩, hw⟩
      · have hw := middle_val_add_unit_x_subgroup hS C hC (C.neg_mem hTNeZero5) t hPos12 hTLtVal hwn hS'
        exact ⟨⟨C.add_mem (C.neg_mem hTNeZero5) hS'.1, hS.point_ne_zero_of_finite_x_val hw⟩, hw⟩
  rw [hL]
  by_cases hm : -ten_pow_eight_le_T - ten_pow_eight_le_T ∈ ArithmeticComputability hS C hC
  · left
    have hsub : candidateFinset.image (fun S => -ten_pow_eight_le_T + S) ⊆ candidateFinset.image (fun S => ten_pow_eight_le_T + S) := by
      intro T hT
      simp only [Finset.mem_image, hMemCandidates] at hT ⊢
      obtain ⟨S, hS', rfl⟩ := hT
      exact ⟨-ten_pow_eight_le_T - ten_pow_eight_le_T + S, (ArithmeticComputability hS C hC).add_mem hm hS', by abel⟩
    rw [Finset.union_eq_left.2 hsub, hCardTranslate]
  · right
    have hd : Disjoint (candidateFinset.image (fun S => ten_pow_eight_le_T + S)) (candidateFinset.image (fun S => -ten_pow_eight_le_T + S)) := by
      rw [Finset.disjoint_left]
      intro T hMemLeft hMemRight
      simp only [Finset.mem_image, hMemCandidates] at hMemLeft hMemRight
      obtain ⟨S, hS', rfl⟩ := hMemLeft
      obtain ⟨S', hS'', h⟩ := hMemRight
      apply hm
      have he : -ten_pow_eight_le_T - ten_pow_eight_le_T = S - S' := by
        rw [show -ten_pow_eight_le_T - ten_pow_eight_le_T = (-ten_pow_eight_le_T + S') - S' - ten_pow_eight_le_T by abel, h]; abel
      rw [he]; exact (ArithmeticComputability hS C hC).sub_mem hS' hS''
    rw [Finset.card_union_of_disjoint hd, hCardTranslate, hCardTranslateNeg]; ring

theorem card_bound_of_level_divisibility (L : Finset ℤ) (a W e : ℤ) (ha : 0 < a) (he : 0 < e) (hW : 0 < W)
    (hDvdW : e ∣ W) (hL : ∀ t ∈ L, 0 < t ∧ t < W ∧ e ∣ 2 * a * t) :
    (L.card : ℤ) * e + e ≤ 2 * a * W := by
  obtain ⟨K, hK⟩ : e ∣ 2 * a * W := Dvd.dvd.mul_left hDvdW _
  have hKPos : 0 < K := by
    by_contra h; rw [not_lt] at h
    have : e * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le h
    have : 0 < 2 * a * W := by positivity
    linarith
  have hinj : Set.InjOn (fun t => 2 * a * t / e) (L : Set ℤ) := by
    intro t ht t' ht' h
    obtain ⟨k, hk⟩ := (hL t ht).2.2
    obtain ⟨k', hk'⟩ := (hL t' ht').2.2
    simp only at h
    rw [hk, hk', Int.mul_ediv_cancel_left _ he.ne', Int.mul_ediv_cancel_left _ he.ne'] at h
    have h2 : 2 * a * t = 2 * a * t' := by rw [hk, hk', h]
    have hTwoANeZero : 2 * a ≠ 0 := by positivity
    exact mul_left_cancel₀ hTwoANeZero h2
  have hmaps : ∀ t ∈ L, 2 * a * t / e ∈ Finset.Ioo 0 K := by
    intro t ht
    obtain ⟨h0, hTBound2, k, hk⟩ := hL t ht
    rw [hk, Int.mul_ediv_cancel_left _ he.ne', Finset.mem_Ioo]
    have h1 : 0 < 2 * a * t := by positivity
    have h2 : 2 * a * t < 2 * a * W := by
      have : 0 < 2 * a := by positivity
      exact mul_lt_mul_of_pos_left hTBound2 this
    constructor
    · by_contra hkReal; rw [not_lt] at hkReal
      have : e * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le hkReal
      linarith
    · by_contra hkReal; rw [not_lt] at hkReal
      have : e * K ≤ e * k := mul_le_mul_of_nonneg_left hkReal he.le
      linarith
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Ioo, sub_zero] at hc
  have hc' : (L.card : ℤ) ≤ K - 1 := by
    have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ K - 1)
    omega
  have : (L.card : ℤ) * e ≤ (K - 1) * e := mul_le_mul_of_nonneg_right hc' he.le
  nlinarith

end OrderedLevels

theorem mul_le_four_mul_sq_of_bounds (N Z M H a L e W : ℤ) (hc : N ≤ Z + M + H + 1) (hDataZ : Z + 1 ≤ a) (hH : H ≤ a)
    (hM : M ≤ 2 * a * L) (hCardBound21 : L * e + e ≤ 2 * a * W) (he : 0 ≤ e) (ha : 0 ≤ a) :
    N * e ≤ 4 * W * a ^ 2 := by
  have h1 : N ≤ 2 * a + 2 * a * L := by linarith
  have a1 := mul_le_mul_of_nonneg_right h1 he
  have a2 := mul_le_mul_of_nonneg_left hCardBound21 (by linarith : (0 : ℤ) ≤ 2 * a)
  nlinarith

section Final

theorem valuativeCertificate_of_torsionBound (hPointInput2 : torsionXValuationBound) : ValuativeCertificate := by
  intro SampleDomain _ _ _ w l hl hNeZero33 C _ K0 e wl hWlSpec hwl hCurveSpec hValSpec hCoeffExpand hK
  classical
  have hCardSmul : ∀ T ∈ C, legendreSubgroupCard l C • T = 0 := by
    intro T hT
    have h := card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩)
    have h2 : ((Nat.card C • (⟨T, hT⟩ : C) : C) : (legendreCurveAt l).toAffine.Point) =
        ((0 : C) : (legendreCurveAt l).toAffine.Point) := by rw [h]
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h2
    exact h2
  have hC : ∀ T ∈ C, (2 * legendreSubgroupCard l C) • T = 0 := by
    intro T hT; rw [mul_smul, hCardSmul T hT, smul_zero]
  have hCardPos : 0 < legendreSubgroupCard l C := Nat.card_pos
  have hW2Nonneg : 0 ≤ w (2 : SampleDomain) := by
    have := addValuation_natCast_nonneg w 2; simpa using this
  have hsplit := hWlSpec
  rw [AddValuation.map_mul] at hsplit
  have hValTwo4 : w (2 : SampleDomain) = 0 :=
    (first_two_eq_zero_of_sum_eq_zero hW2Nonneg (addValuation_natCast_nonneg w _) le_rfl (by rw [add_zero]; exact hsplit)).1
  have hWPos4 : 0 < w l := by rw [hwl]; exact_mod_cast hCurveSpec
  have hS : AdmissibleSetup l w (2 * legendreSubgroupCard l C) :=
    { hl := hl, hNeZero33 := hNeZero33, hPointInput2 := hPointInput2, hwl := hWPos4, hn := by omega,
      hwn := by push_cast; exact hWlSpec, hValTwo4 := hValTwo4,
      he0 := by rw [mul_comm, mul_smul, two_smul_zero_x_point, smul_zero] }
  obtain ⟨k, hk⟩ := hK l hValSpec hl
  rw [hwl] at hk
  have hWlEq2 : (wl : ℤ) = e * k := WithTop.coe_eq_coe.1 hk
  have hEPos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at hWlEq2; simp at hWlEq2; omega
    · exact h
  have hEDvdWl : (e : ℤ) ∣ (wl : ℤ) := ⟨k, hWlEq2⟩
  have hfin : (C : Set (legendreCurveAt l).toAffine.Point).Finite := Set.toFinite _
  have hFinite2 : (ArithmeticComputability hS C hC : Set (legendreCurveAt l).toAffine.Point).Finite := hfin.subset (fun x hx => hx.1)
  set smallCols := hfin.toFinset.erase 0 with hSetEq13
  have hCs : ∀ T, T ∈ smallCols ↔ T ∈ C ∧ T ≠ 0 := by
    intro T; rw [hSetEq13, Finset.mem_erase, Set.Finite.mem_toFinset]; exact and_comm
  have hSetEq3 : (smallCols : Set (legendreCurveAt l).toAffine.Point) = nonzeroSubgroupPoints l C := by
    ext T; rw [Finset.mem_coe, hCs]; rfl
  set candidateFinset := hFinite2.toFinset with hCandidateFinset
  have hMemCandidates : ∀ T, T ∈ candidateFinset ↔ T ∈ ArithmeticComputability hS C hC := fun T => Set.Finite.mem_toFinset _
  have hN : legendreSubgroupCard l C = smallCols.card + 1 := by
    rw [hSetEq13, Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).2 C.zero_mem), legendreSubgroupCard,
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  have hα : Nat.card (ArithmeticComputability hS C hC) = candidateFinset.card := by
    rw [hCandidateFinset, ← Set.ncard_eq_toFinset_card _ hFinite2, ← Nat.card_coe_set_eq]
    rfl
  have hCandCardPos : 0 < candidateFinset.card := Finset.card_pos.2 ⟨0, (hMemCandidates 0).2 (ArithmeticComputability hS C hC).zero_mem⟩
  have hCoeffMem : ∀ i, (((smallCols.val.map pointX2).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0 := by
    intro i; rw [← subgroup_poly_eq_multiset_prod C smallCols hSetEq3]; exact hCoeffExpand i

  have hnn : ∀ T ∈ smallCols, 0 ≤ w (pointX2 T) := fun T hT =>
    hS.valuation_pointX_nonneg (hC T ((hCs T).1 hT).1) ((hCs T).1 hT).2
  set Z := smallCols.filter (fun T => w (pointX2 T) = 0) with hZDef
  set TowerSandwichBounds := smallCols.filter (fun T => 0 < w (pointX2 T) ∧ w (pointX2 T) < w l) with hFilterDef2
  set largeValPoints := smallCols.filter (fun T => w l ≤ w (pointX2 T)) with hTDef3
  have hcover : smallCols.card ≤ Z.card + TowerSandwichBounds.card + largeValPoints.card := by
    have hsub : smallCols ⊆ Z ∪ TowerSandwichBounds ∪ largeValPoints := by
      intro T hT
      simp only [hZDef, hFilterDef2, hTDef3, Finset.mem_union, Finset.mem_filter]
      rcases (hnn T hT).lt_or_eq with h | h
      · rcases lt_or_ge (w (pointX2 T)) (w l) with h' | h'
        · exact Or.inl (Or.inr ⟨hT, h, h'⟩)
        · exact Or.inr ⟨hT, h'⟩
      · exact Or.inl (Or.inl ⟨hT, h.symm⟩)
    calc smallCols.card ≤ (Z ∪ TowerSandwichBounds ∪ largeValPoints).card := Finset.card_le_card hsub
      _ ≤ (Z ∪ TowerSandwichBounds).card + largeValPoints.card := Finset.card_union_le _ _
      _ ≤ Z.card + TowerSandwichBounds.card + largeValPoints.card := by have := Finset.card_union_le Z TowerSandwichBounds; omega
  have hDataZ : Z.card + 1 ≤ candidateFinset.card := by
    have hsub : Z ⊆ candidateFinset.erase 0 := by
      intro T hT
      rw [hZDef, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_erase, hMemCandidates]
      exact ⟨hT.1.2, hT.1.1, Or.inr hT.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((hMemCandidates 0).2 (ArithmeticComputability hS C hC).zero_mem)] at this
    omega
  have hH : largeValPoints.card ≤ candidateFinset.card := by
    rcases largeValPoints.eq_empty_or_nonempty with h | ⟨T1, hStepInput6⟩
    · rw [h, Finset.card_empty]; exact Nat.zero_le _
    rw [hTDef3, Finset.mem_filter, hCs] at hStepInput6
    have hsub : largeValPoints ⊆ candidateFinset.image (fun S => T1 + S) := by
      intro T hT
      rw [hTDef3, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_image]
      exact ⟨T - T1, (hMemCandidates _).2 (sub_mem_unit_x_of_high_val hS C hC hT.1.1 hStepInput6.1.1 hT.1.2 hStepInput6.1.2 hT.2 hStepInput6.2),
        by abel⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hValProps : ∀ ten_pow_eight_le_T ∈ TowerSandwichBounds, 0 < val w ten_pow_eight_le_T ∧ ((val w ten_pow_eight_le_T : ℤ) : WithTop ℤ) < w l ∧
      w (pointX2 ten_pow_eight_le_T) = ((val w ten_pow_eight_le_T : ℤ) : WithTop ℤ) ∧ ten_pow_eight_le_T ∈ C := by
    intro ten_pow_eight_le_T hTNeZero5
    rw [hFilterDef2, Finset.mem_filter, hCs] at hTNeZero5
    obtain ⟨⟨hTMem14, _⟩, h0, hl'⟩ := hTNeZero5
    have hNonzero : w (pointX2 ten_pow_eight_le_T) ≠ ⊤ := ne_top_of_lt hl'
    have heq : w (pointX2 ten_pow_eight_le_T) = ((val w ten_pow_eight_le_T : ℤ) : WithTop ℤ) := (coe_untopD_of_ne_top hNonzero).symm
    refine ⟨?_, by rw [← heq]; exact hl', heq, hTMem14⟩
    rw [heq] at h0; exact_mod_cast h0
  have hFilterCard : ∀ ten_pow_eight_le_T ∈ TowerSandwichBounds,
      (smallCols.filter (fun T => w (pointX2 T) = ((val w ten_pow_eight_le_T : ℤ) : WithTop ℤ))).card = candidateFinset.card ∨
        (smallCols.filter (fun T => w (pointX2 T) = ((val w ten_pow_eight_le_T : ℤ) : WithTop ℤ))).card = 2 * candidateFinset.card := by
    intro ten_pow_eight_le_T hTNeZero5
    obtain ⟨h0, hl', heq, hTMem14⟩ := hValProps ten_pow_eight_le_T hTNeZero5
    exact middle_level_card_eq_one_or_two_cosets hS C hC smallCols hCs candidateFinset hMemCandidates hTMem14 _ h0 hl' heq
  have hCardLe : TowerSandwichBounds.card ≤ (2 * candidateFinset.card) * (TowerSandwichBounds.image (val w)).card := by
    apply Finset.card_le_mul_card_image
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨ten_pow_eight_le_T, hTNeZero5, rfl⟩ := ht
    have hsub : TowerSandwichBounds.filter (fun T => val w T = val w ten_pow_eight_le_T) ⊆
        smallCols.filter (fun T => w (pointX2 T) = ((val w ten_pow_eight_le_T : ℤ) : WithTop ℤ)) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨-, -, heq, -⟩ := hValProps T hT.1
      have hTMem := hT.1
      rw [hFilterDef2, Finset.mem_filter] at hTMem
      rw [Finset.mem_filter]
      exact ⟨hTMem.1, by rw [heq, hT.2]⟩
    have := Finset.card_le_card hsub
    rcases hFilterCard ten_pow_eight_le_T hTNeZero5 with h | h <;> omega
  have hdvd : ∀ t ∈ TowerSandwichBounds.image (val w),
      0 < t ∧ t < (wl : ℤ) ∧ (e : ℤ) ∣ 2 * (candidateFinset.card : ℤ) * t := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨ten_pow_eight_le_T, hTNeZero5, rfl⟩ := ht
    obtain ⟨h0, hl', heq, hTMem14⟩ := hValProps ten_pow_eight_le_T hTNeZero5
    refine ⟨h0, ?_, ?_⟩
    · rw [hwl] at hl'; exact_mod_cast hl'
    · have hd := sum_val_le_eq_prev_add_level (w := w) smallCols (val w ten_pow_eight_le_T)
      have d1 := dvd_sum_val_of_coeffs_mem K0 e hK smallCols hCoeffMem (val w ten_pow_eight_le_T)
      have d2 := dvd_sum_val_of_coeffs_mem K0 e hK smallCols hCoeffMem (val w ten_pow_eight_le_T - 1)
      have d3 : (e : ℤ) ∣
          ((smallCols.filter (fun T => w (pointX2 T) = ((val w ten_pow_eight_le_T : ℤ) : WithTop ℤ))).card : ℤ) * val w ten_pow_eight_le_T := by
        have := dvd_sub d1 d2
        rwa [hd, add_sub_cancel_left] at this
      rcases hFilterCard ten_pow_eight_le_T hTNeZero5 with h | h
      · rw [h] at d3
        have : 2 * (candidateFinset.card : ℤ) * val w ten_pow_eight_le_T = 2 * ((candidateFinset.card : ℤ) * val w ten_pow_eight_le_T) := by ring
        rw [this]; exact Dvd.dvd.mul_left d3 2
      · rw [h] at d3; push_cast at d3; exact d3
  have hCardBound21 := card_bound_of_level_divisibility (TowerSandwichBounds.image (val w)) (candidateFinset.card : ℤ) (wl : ℤ) (e : ℤ)
    (by exact_mod_cast hCandCardPos) (by exact_mod_cast hEPos) (by exact_mod_cast hCurveSpec) hEDvdWl hdvd
  refine ⟨ArithmeticComputability hS C hC, fun T => Iff.rfl, ?_, ?_⟩
  · intro h
    rcases h.2 with h0 | h0
    · exact absurd h0 (by simp [legendreAffineOrigin])
    · rw [point_x_zero_x_point, AddValuation.map_zero] at h0; exact absurd h0 (by simp)
  · rw [hα]
    have hM' : (TowerSandwichBounds.card : ℤ) ≤ 2 * (candidateFinset.card : ℤ) * (TowerSandwichBounds.image (val w)).card := by
      exact_mod_cast hCardLe
    have hc' : ((legendreSubgroupCard l C : ℕ) : ℤ) ≤ Z.card + TowerSandwichBounds.card + largeValPoints.card + 1 := by
      rw [hN]; exact_mod_cast Nat.add_le_add_right hcover 1
    have hZ' : (Z.card : ℤ) + 1 ≤ candidateFinset.card := by exact_mod_cast hDataZ
    have hCardLeCand : (largeValPoints.card : ℤ) ≤ candidateFinset.card := by exact_mod_cast hH
    have hBound := mul_le_four_mul_sq_of_bounds _ _ _ _ _ _ _ _ hc' hZ' hCardLeCand hM' hCardBound21 (Nat.cast_nonneg e)
      (Nat.cast_nonneg candidateFinset.card)
    exact_mod_cast hBound

end Final

end CyclicIsogenyBounds.C.Reduction17

namespace CyclicIsogenyBounds.C

theorem valuative_certificate2 : CyclicIsogenyBounds.C.ValuativeCertificate := Reduction17.valuativeCertificate_of_torsionBound torsion_x_valuation_bound

end CyclicIsogenyBounds.C
