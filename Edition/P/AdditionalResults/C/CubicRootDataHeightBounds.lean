/- Reading edition
Combines torsion coordinate algebraicity with local bounds for cubic roots and coefficient
sums to bound the normalized logarithmic height of the nine root data coordinates.
-/

import Mathlib
import P.AdditionalResults.I.IsogenyHeightBoundAssembly
import P.AdditionalResults.L.LatticeQuotientIsogenyFormulas
import P.AdditionalResults.W.WeierstrassUniformizationGroupLaw
import P.AdditionalResults.T.TorsionHeightBoundAssembly
import P.AdditionalResults.L.LegendreTorsionValuationEstimate
import P.AdditionalResults.C.ComplexLegendreTorsionEstimate
import P.AdditionalResults.L.LocalAndGlobalPolynomialHeightBounds
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.CubicRootHeights

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma lattice_le {l : ℂ} (Λ : PeriodData l) : Λ.L1.lattice ≤ Λ.L2.lattice := by
  unfold PeriodPair.lattice
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · rw [Λ.hOmegaOne2]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))
  · rw [Set.mem_singleton_iff.mp hz, Λ.hM1]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))

lemma ne_zero_and_ne_one2 {l : ℂ} (Λ : PeriodData l) : l ≠ 0 ∧ l ≠ 1 := by
  have key : ¬ (l = 0 ∨ l = 1) := by
    intro hl
    obtain ⟨z, hz, hwp⟩ := CyclicIsogenyBounds.PeriodMethod.weierstrass_p_surjective_off_lattice Λ.L1 (l + legendreA2Coeff l / 3)
    have hns := CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.uniformization_nonsingular Λ.L1 (legendreA2Coeff l) hz
    rw [CyclicIsogenyBounds.PeriodMethod.U.shifted_curve_eq_legendre_curve Λ.L1 l Λ.eval_L1] at hns
    have hx : CyclicIsogenyBounds.PeriodMethod.U.hxPowPos Λ.L1 (legendreA2Coeff l) z = l := by
      simp only [CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, hwp]; ring
    rw [hx] at hns
    rw [nonsingular_iff', equation_iff'] at hns
    obtain ⟨he, hd⟩ := hns
    simp only [legendreCurveAt, legendreA2Coeff] at he hd
    have hy : CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2 Λ.L1 z = 0 := by
      rcases hl with rfl | rfl
      · have : CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2 Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
      · have : CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2 Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
    rw [hy] at hd
    rcases hl with rfl | rfl <;> norm_num at hd
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

end

end CyclicIsogenyBounds.PeriodMethod.CubicRootHeights

namespace CyclicIsogenyBounds.PeriodMethod.CubicRootHeights

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma nsmul_eq_zero_of_curve_eq (W₁ W₂ : WeierstrassCurve ℂ) (hW : W₁ = W₂) (x y : ℂ)
    (h1 : W₁.toAffine.Nonsingular x y) (h2 : W₂.toAffine.Nonsingular x y) (n : ℕ)
    (hn : n • (Point.some x y h2 : W₂.toAffine.Point) = 0) :
    n • (Point.some x y h1 : W₁.toAffine.Point) = 0 := by
  subst hW
  exact hn

lemma cellSide_map (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l) :
    (legendreCurveAt lF).map (algebraMap F ℂ) = legendreCurveAt l := by
  simp only [WeierstrassCurve.map, legendreCurveAt, legendreA2Coeff, map_zero, map_neg, map_add, map_one,
    IntermediateField.algebraMap_apply, hl]

lemma descend_nonzero_torsion_point (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l)
    (T : (legendreCurveAt l).toAffine.Point) (hT : T ≠ 0) (hx : pointX2 T ∈ F) (hy : CyclicIsogenyBounds.V.hInvLogMulLe T ∈ F) (n : ℕ)
    (hn : n • T = 0) :
    ∃ rationalTrace : (legendreCurveAt lF).toAffine.Point, ((pointX2 rationalTrace : F) : ℂ) = pointX2 T ∧ n • rationalTrace = 0 ∧ rationalTrace ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have hx' : x ∈ F := hx
    have hy' : y ∈ F := hy
    have hW := cellSide_map F lF hl
    have hF : (legendreCurveAt lF).toAffine.Nonsingular (⟨x, hx'⟩ : F) ⟨y, hy'⟩ := by
      rw [← WeierstrassCurve.Affine.map_nonsingular (W := (legendreCurveAt lF).toAffine)
        (f := algebraMap F ℂ) (algebraMap F ℂ).injective]
      show ((legendreCurveAt lF).map (algebraMap F ℂ)).toAffine.Nonsingular x y
      rw [hW]
      exact h
    refine ⟨.some _ _ hF, rfl, ?_, Point.some_ne_zero _⟩
    have hinj : Function.Injective (CyclicIsogenyBounds.V.quarterMin lF ℂ) := Point.map_injective _
    apply hinj
    rw [map_nsmul, map_zero]
    exact nsmul_eq_zero_of_curve_eq ((legendreCurveAt lF).baseChange ℂ) (legendreCurveAt l) hW x y _ h n hn

lemma exists_numberField_containing2 (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (S : Set ℂ)
    (hS : S.Finite) (hIntegral69 : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ (∀ a, ι a ∈ F) ∧ S ⊆ F := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin hIntegral69
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S, inferInstance, ?_, ?_⟩
  · intro a
    exact (le_sup_left : ι.toRatAlgHom.fieldRange ≤ _) ⟨a, rfl⟩
  · intro x hx
    exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin ℚ S hx)

section Bounds

variable {F : Type} [Field F]

lemma monic_cubic_root_le_nonarch (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {r a b c : F}
    {B : ℝ} (hB : 1 ≤ B) (ha : w a ≤ B) (hb : w b ≤ B) (hc : w c ≤ B)
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ B := by
  by_contra hr
  rw [not_le] at hr
  have h1 : 1 < w r := lt_of_le_of_lt hB hr
  have hCubeEq2 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ B * w r ^ 2 := by
    rw [hCubeEq2, AbsoluteValue.map_neg]
    have p1 : w (a * r ^ 2) ≤ B * w r ^ 2 := by
      rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_right ha (by positivity)
    have p2 : w (b * r) ≤ B * w r ^ 2 := by
      rw [map_mul]
      have : w r ≤ w r ^ 2 := by nlinarith
      calc w b * w r ≤ B * w r := mul_le_mul_of_nonneg_right hb (w.nonneg _)
        _ ≤ B * w r ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
    have hWcLe : w c ≤ B * w r ^ 2 := by
      have : 1 ≤ w r ^ 2 := by nlinarith
      nlinarith
    exact (hna _ _).trans (max_le ((hna _ _).trans (max_le p1 p2)) hWcLe)
  rw [map_pow] at e
  have hpos : 0 < w r ^ 2 := by positivity
  have : w r * w r ^ 2 ≤ B * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right this hpos
  linarith

lemma monic_cubic_root_le_coeff_sum (w : AbsoluteValue F ℝ) {r a b c : F}
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ 1 + w a + w b + w c := by
  by_cases hr : w r ≤ 1
  · have := w.nonneg a; have := w.nonneg b; have := w.nonneg c; linarith
  rw [not_le] at hr
  have hCubeEq2 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ w a * w r ^ 2 + w b * w r + w c := by
    rw [hCubeEq2, AbsoluteValue.map_neg]
    calc w (a * r ^ 2 + b * r + c) ≤ w (a * r ^ 2 + b * r) + w c := w.add_le _ _
      _ ≤ w (a * r ^ 2) + w (b * r) + w c := by linarith [w.add_le (a * r ^ 2) (b * r)]
      _ = _ := by rw [map_mul, map_mul, map_pow]
  rw [map_pow] at e
  have ha := w.nonneg a; have hb := w.nonneg b; have hc := w.nonneg c
  have h2 : w r ≤ w r ^ 2 := by nlinarith
  have h3 : 1 ≤ w r ^ 2 := by nlinarith
  have e2 : w r * w r ^ 2 ≤ (w a + w b + w c) * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right e2 (by positivity)
  linarith

end Bounds

end

end CyclicIsogenyBounds.PeriodMethod.CubicRootHeights

namespace CyclicIsogenyBounds.PeriodMethod.CubicRootHeights

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.V.HeightBoundAssembly3

noncomputable section

section Entries

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

def WeightedSlTwoNormEstimate {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (3 * x i ^ 2 + 2 * legendreA2Coeff l * x i + l)

def WeightedMaximum {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (2 * (x i * (x i - 1) * (x i - l)) + x i * (3 * x i ^ 2 + 2 * legendreA2Coeff l * x i + l))

lemma kernel_sums_le_nonarch (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {α : Type*} (s : Set α) (hs : s.Finite) (x : α → F) (l : F)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (WeightedSlTwoNormEstimate s x l) ≤ X ^ 2 ∧ w (WeightedMaximum s x l) ≤ X ^ 3 := by
  have hXNonneg23 : 0 ≤ X := by linarith
  have hWidthBound : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have hAlphaLe2 : w (legendreA2Coeff l) ≤ X := by
    unfold legendreA2Coeff
    rw [AbsoluteValue.map_neg]
    exact abv_add_le_of_ultrametric w hna hWidthBound hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * legendreA2Coeff l * x i + l) ≤ X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    refine abv_add_le_of_ultrametric w hna (abv_add_le_of_ultrametric w hna ?_ ?_) (hl.trans hX2)
    · exact abv_ofNat_mul_le w hint 3 (abv_pow_le w hxi 2)
    · exact (abv_mul_le_mul w (abv_ofNat_mul_le w hint 2 hAlphaLe2) hxi hXNonneg23).trans_eq (by ring)
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    exact (abv_mul_le_mul w (abv_mul_le_mul w hxi (abv_sub_le_of_ultrametric w hna hxi hWidthBound) hXNonneg23) (abv_sub_le_of_ultrametric w hna hxi hl)
      (by positivity)).trans_eq (by ring)
  refine ⟨abv_finsum_le_of_ultrametric w hna hs _ _ (by positivity) hf', ?_⟩
  refine abv_finsum_le_of_ultrametric w hna hs _ _ (by positivity) fun i hi => ?_
  refine abv_add_le_of_ultrametric w hna (abv_ofNat_mul_le w hint 2 (hf i hi)) ?_
  exact (abv_mul_le_mul w (hx i hi) (hf' i hi) hXNonneg23).trans_eq (by ring)

lemma kernel_sums_le_arch (w : AbsoluteValue F ℝ) (hNatCast4 : ∀ k : ℕ, w (k : F) = k) {α : Type*} (s : Set α)
    (hs : s.Finite) (x : α → F) (l : F) (N X : ℝ) (hN : (s.ncard : ℝ) ≤ N) (hX : 1 ≤ X)
    (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (WeightedSlTwoNormEstimate s x l) ≤ N * (8 * X ^ 2) ∧ w (WeightedMaximum s x l) ≤ N * (16 * X ^ 3) := by
  have hXNonneg23 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hsum : ∀ (g : α → F) (B : ℝ), 0 ≤ B → (∀ i ∈ s, w (g i) ≤ B) →
      w (∑ᶠ i ∈ s, g i) ≤ N * B := fun g B hB h =>
    (abv_finsum_le_card_mul w hs g B h).trans (mul_le_mul_of_nonneg_right hN hB)
  have hAlphaLe2 : w (legendreA2Coeff l) ≤ 2 * X := by
    unfold legendreA2Coeff
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * legendreA2Coeff l * x i + l) ≤ 8 * X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    have e1 := w.add_le (3 * x i ^ 2 + 2 * legendreA2Coeff l * x i) l
    have e2 := w.add_le (3 * x i ^ 2) (2 * legendreA2Coeff l * x i)
    rw [abv_ofNat_mul_eq w hNatCast4 3, map_mul, abv_ofNat_mul_eq w hNatCast4 2, map_pow] at e2
    have p1 : w (x i) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxi 2
    have p2 : w (legendreA2Coeff l) * w (x i) ≤ (2 * X) * X := mul_le_mul hAlphaLe2 hxi (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ 4 * X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    have hWSubOneLe : w (x i - 1) ≤ 2 * X := by
      have := abv_sub_le_add w (x i) 1
      rw [map_one] at this
      linarith
    have hWSubLLe : w (x i - l) ≤ 2 * X := by
      have := abv_sub_le_add w (x i) l
      linarith
    exact (abv_mul_le_mul w (abv_mul_le_mul w hxi hWSubOneLe hXNonneg23) hWSubLLe (by positivity)).trans_eq (by ring)
  refine ⟨hsum _ _ (by positivity) hf', hsum _ _ (by positivity) fun i hi => ?_⟩
  have e := w.add_le (2 * (x i * (x i - 1) * (x i - l))) (x i * (3 * x i ^ 2 + 2 * legendreA2Coeff l * x i + l))
  rw [abv_ofNat_mul_eq w hNatCast4 2] at e
  have em := map_mul w (x i) (3 * x i ^ 2 + 2 * legendreA2Coeff l * x i + l)
  have p := mul_le_mul (hx i hi) (hf' i hi) (w.nonneg _) hXNonneg23
  have := hf i hi
  have e2 : (OfNat.ofNat 2 : ℝ) = 2 := rfl
  nlinarith

structure IsTranslationBound (l t1 t2 : F) (r : Fin 3 → F) : Prop where
  c2 : -(r 0 + r 1 + r 2) = -(1 + l)
  c1 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = l - 5 * t1
  c0 : -(r 0 * r 1 * r 2) = -4 * legendreA2Coeff l * t1 - 7 * t2

lemma root_cubic (r : Fin 3 → F) (i : Fin 3) :
    r i ^ 3 + (-(r 0 + r 1 + r 2)) * r i ^ 2 + (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * r i +
      (-(r 0 * r 1 * r 2)) = 0 := by
  fin_cases i <;> simp <;> ring

lemma root_data_coords_le_nonarch (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {l t1 t2 : F} {r : Fin 3 → F} (hR : IsTranslationBound l t1 t2 r)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (h1 : w t1 ≤ X ^ 2) (h2 : w t2 ≤ X ^ 3) :
    ∀ i : Fin 8, w (coefficientVector4 l r i.succ) ≤ X ^ 3 := by
  have hXNonneg23 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hSqLeCube5 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hWidthBound : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have hAlphaLe2 : w (legendreA2Coeff l) ≤ X := by
    unfold legendreA2Coeff
    rw [AbsoluteValue.map_neg]
    exact abv_add_le_of_ultrametric w hna hWidthBound hl
  have e3 : w (-(r 0 + r 1 + r 2)) ≤ X ^ 3 := by
    rw [hR.c2]; exact hAlphaLe2.trans (hX2.trans hSqLeCube5)
  have eventually_chart_bound : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X ^ 3 := by
    rw [hR.c1]; exact (abv_sub_le_of_ultrametric w hna (hl.trans hX2) (abv_ofNat_mul_le w hint 5 h1)).trans hSqLeCube5
  have hProdLe20 : w (-(r 0 * r 1 * r 2)) ≤ X ^ 3 := by
    rw [hR.c0]
    refine abv_sub_le_of_ultrametric w hna ?_ (abv_ofNat_mul_le w hint 7 h2)
    have : w (-4 * legendreA2Coeff l * t1) = w (4 * (legendreA2Coeff l * t1)) := by
      rw [show (-4 : F) * legendreA2Coeff l * t1 = -(4 * (legendreA2Coeff l * t1)) by ring, AbsoluteValue.map_neg]
    rw [this]
    exact abv_ofNat_mul_le w hint 4 ((abv_mul_le_mul w hAlphaLe2 h1 hXNonneg23).trans_eq (by ring))
  have hr : ∀ j : Fin 3, w (r j) ≤ X ^ 3 := fun j =>
    monic_cubic_root_le_nonarch w hna (one_le_pow₀ hX) e3 eventually_chart_bound hProdLe20 (root_cubic r j)
  intro i
  fin_cases i
  · exact hl.trans (hX2.trans hSqLeCube5)
  · show w (-(1 + l)) ≤ _
    exact (show w (legendreA2Coeff l) ≤ X by exact hAlphaLe2).trans (hX2.trans hSqLeCube5)
  · exact e3
  · exact eventually_chart_bound
  · exact hProdLe20
  · exact hr 0
  · exact hr 1
  · exact hr 2

lemma root_data_coords_le_arch (w : AbsoluteValue F ℝ) (hNatCast4 : ∀ k : ℕ, w (k : F) = k) {l t1 t2 : F}
    {r : Fin 3 → F} (hR : IsTranslationBound l t1 t2 r) (N X : ℝ) (hN : 1 ≤ N) (hX : 1 ≤ X) (hl : w l ≤ X)
    (h1 : w t1 ≤ N * (8 * X ^ 2)) (h2 : w t2 ≤ N * (16 * X ^ 3)) :
    ∀ i : Fin 8, w (coefficientVector4 l r i.succ) ≤ 220 * N * X ^ 3 := by
  have hXNonneg23 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hSqLeCube5 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hNX : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN
  have hAlphaLe2 : w (legendreA2Coeff l) ≤ 2 * X := by
    unfold legendreA2Coeff
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have e3 : w (-(r 0 + r 1 + r 2)) ≤ 2 * X := by rw [hR.c2]; exact hAlphaLe2
  have eventually_chart_bound : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X + 40 * N * X ^ 2 := by
    rw [hR.c1]
    have := abv_sub_le_add w l (5 * t1)
    rw [abv_ofNat_mul_eq w hNatCast4 5] at this
    linarith
  have hProdLe20 : w (-(r 0 * r 1 * r 2)) ≤ 176 * N * X ^ 3 := by
    rw [hR.c0]
    have := abv_sub_le_add w (-4 * legendreA2Coeff l * t1) (7 * t2)
    rw [abv_ofNat_mul_eq w hNatCast4 7] at this
    have h4 : w (-4 * legendreA2Coeff l * t1) = 4 * (w (legendreA2Coeff l) * w t1) := by
      rw [show (-4 : F) * legendreA2Coeff l * t1 = -(4 * (legendreA2Coeff l * t1)) by ring, AbsoluteValue.map_neg,
        abv_ofNat_mul_eq w hNatCast4 4, map_mul]
    have p : w (legendreA2Coeff l) * w t1 ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul hAlphaLe2 h1 (w.nonneg _) (by positivity)
    nlinarith
  have hr : ∀ j : Fin 3, w (r j) ≤ 220 * N * X ^ 3 := by
    intro j
    have := monic_cubic_root_le_coeff_sum w (root_cubic r j)
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  have hXLeNX3 : X ≤ N * X ^ 3 := hX2.trans (hSqLeCube5.trans hNX)
  intro i
  fin_cases i
  · show w l ≤ _; nlinarith
  · show w (-(1 + l)) ≤ _
    have : w (legendreA2Coeff l) ≤ 2 * X := hAlphaLe2
    unfold legendreA2Coeff at this
    nlinarith
  · show w (-(r 0 + r 1 + r 2)) ≤ _; nlinarith
  · show w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ _
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  · show w (-(r 0 * r 1 * r 2)) ≤ _; nlinarith
  · exact hr 0
  · exact hr 1
  · exact hr 2

end Entries

end

end CyclicIsogenyBounds.PeriodMethod.CubicRootHeights

namespace CyclicIsogenyBounds.PeriodMethod.CubicRootHeights

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.V.HeightBoundAssembly3 NumberField

noncomputable section

lemma monic_cubic_coeffs_eq {R : Type} [CommRing R] (a b c a' b' c' : R)
    (h : X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c =
      X ^ 3 + Polynomial.C a' * X ^ 2 + Polynomial.C b' * X + Polynomial.C c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp [coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

lemma prod_three_linear_factors {R : Type} [CommRing R] (ρ : Fin 3 → R) :
    ∏ i : Fin 3, (X - Polynomial.C (ρ i)) =
      X ^ 3 + Polynomial.C (-(ρ 0 + ρ 1 + ρ 2)) * X ^ 2 +
        Polynomial.C (ρ 0 * ρ 1 + ρ 0 * ρ 2 + ρ 1 * ρ 2) * X + Polynomial.C (-(ρ 0 * ρ 1 * ρ 2)) := by
  rw [Fin.prod_univ_three]
  simp only [map_neg, map_add, map_mul]
  ring

lemma log_million_le : Real.log ((10 : ℝ) ^ 6) ≤ 143 / 10 := by
  have hExp14 : (10 : ℝ) ^ 6 < Real.exp 14 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ^ 6 < 2.7182818283 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h.le 14
  have := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hExp14
  exact le_of_lt (this.trans (by norm_num))

theorem cubic_root_data_height_bound (hUInput : CyclicIsogenyBounds.PeriodMethod.U.LegendreTorsionCoordinatesAlgebraic) : CyclicIsogenyBounds.PeriodMethod.IsogenyHeightAssembly.CubicRootDataHeightBound := by
  intro l Λ K1 _ _ ι l1 r hR2 hg
  obtain ⟨hLambdaFst, hLambdaNeOne⟩ := ne_zero_and_ne_one2 Λ
  have hLambdaAux := lattice_le Λ
  set sameValueAt := CyclicIsogenyBounds.PeriodMethod.U.latticeImageSubgroup Λ.L1 Λ.L2 (legendreA2Coeff l) (legendreCurveAt l) with hCEq
  haveI : Finite sameValueAt := (CyclicIsogenyBounds.PeriodMethod.finite_subgroup_and_rational_x l Λ.L1 Λ.L2 Λ.eval_L1 hLambdaAux).1
  have hValueEqN : legendreSubgroupCard l sameValueAt = Λ.N := CyclicIsogenyBounds.PeriodMethod.subgroup_size_determinant_formula l Λ.L1 Λ.L2 Λ.M Λ.eval_L1 Λ.hOmegaOne2 Λ.hM1
  have hCoeffTwo : Λ.toPoint2 2 = g l sameValueAt := by
    have hb : Λ.matrixBlock 2 = Λ.L2 := by simp [PeriodData.matrixBlock]
    rw [PeriodData.toPoint2, hb]
    exact CyclicIsogenyBounds.PeriodMethod.overlattice_cubic_eq_quotient l Λ.L1 Λ.L2 Λ.eval_L1 hLambdaAux
  have hn : 0 < legendreSubgroupCard l sameValueAt := card_pos2 l sameValueAt
  rw [hCoeffTwo, prod_three_linear_factors] at hg
  obtain ⟨coeffData, hc1, hc0⟩ := monic_cubic_coeffs_eq _ _ _ _ _ _ hg
  have hLAlg : IsAlgebraic ℚ l := by
    rw [← hR2]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l1).algHom ι.toRatAlgHom
  have hIntegralCoords : ∀ T ∈ nonzeroSubgroupPoints l sameValueAt, IsIntegral ℚ (pointX2 T) ∧ IsIntegral ℚ (CyclicIsogenyBounds.V.hInvLogMulLe T) := by
    intro T hT
    cases T with
    | zero => exact absurd rfl hT.2
    | some x y h =>
      have hTorsion := card_smul_eq_zero l sameValueAt hT.1
      have hfo : addOrderOf (Point.some x y h : (legendreCurveAt l).toAffine.Point) ≠ 0 :=
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hn, hTorsion⟩).addOrderOf_pos.ne'
      obtain ⟨ha, hb⟩ := hUInput l hLAlg x y h hfo
      exact ⟨ha.isIntegral, hb.isIntegral⟩
  set S : Set ℂ := pointX2 '' nonzeroSubgroupPoints l sameValueAt ∪ CyclicIsogenyBounds.V.hInvLogMulLe '' nonzeroSubgroupPoints l sameValueAt with hS
  have hSFinite : S.Finite := ((nonzeroSubgroupPoints_finite l sameValueAt).image _).union ((nonzeroSubgroupPoints_finite l sameValueAt).image _)
  have hSIntegral : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact (hIntegralCoords T hT).1
    · exact (hIntegralCoords T hT).2
  obtain ⟨F, hfd, hFEmbed, hFContains⟩ := exists_numberField_containing2 K1 ι S hSFinite hSIntegral
  have : NumberField F := {}
  let φ : K1 →+* F := ι.codRestrict F hFEmbed
  have hφ : ∀ a, ((φ a : F) : ℂ) = ι a := fun a => rfl
  set lF : F := φ l1 with hLevelDef
  have hLFEq : (lF : ℂ) = l := hR2
  have hLFNeZero : lF ≠ 0 := by
    intro h; apply hLambdaFst; rw [← hLFEq, h]; rfl
  have hLFNeOne : lF ≠ 1 := by
    intro h; apply hLambdaNeOne; rw [← hLFEq, h]; rfl
  let toFieldX : (legendreCurveAt l).toAffine.Point → F := fun T =>
    @dite _ (pointX2 T ∈ F) (Classical.propDecidable _) (fun h => ⟨pointX2 T, h⟩) (fun _ => 0)
  have hxF : ∀ T ∈ nonzeroSubgroupPoints l sameValueAt, ((toFieldX T : F) : ℂ) = pointX2 T := by
    intro T hT
    simp only [toFieldX]
    split
    · rfl
    · next h => exact absurd (hFContains (Or.inl ⟨T, hT, rfl⟩)) h
  have hLiftPoint : ∀ T ∈ nonzeroSubgroupPoints l sameValueAt, ∃ rationalTrace : (legendreCurveAt lF).toAffine.Point,
      pointX2 rationalTrace = toFieldX T ∧ legendreSubgroupCard l sameValueAt • rationalTrace = 0 ∧ rationalTrace ≠ 0 := by
    intro T hT
    obtain ⟨rationalTrace, h1, h2, h3⟩ := descend_nonzero_torsion_point F lF hLFEq T hT.2 (hFContains (Or.inl ⟨T, hT, rfl⟩))
      (hFContains (Or.inr ⟨T, hT, rfl⟩)) _ (card_smul_eq_zero l sameValueAt hT.1)
    exact ⟨rationalTrace, Subtype.ext (h1.trans (hxF T hT).symm), h2, h3⟩
  set sumF : F := WeightedSlTwoNormEstimate (nonzeroSubgroupPoints l sameValueAt) toFieldX lF with hSumFDef
  set secondSumF : F := WeightedMaximum (nonzeroSubgroupPoints l sameValueAt) toFieldX lF with hSecondSumFDef
  have hFinite := nonzeroSubgroupPoints_finite l sameValueAt
  have hA : ∀ z : F, algebraMap F ℂ z = (z : ℂ) := fun _ => rfl
  have hSumFCast : (sumF : ℂ) = subgroupDerivativeSum l sameValueAt := by
    rw [hSumFDef, WeightedSlTwoNormEstimate, subgroupDerivativeSum, finsum_mem_eq_finite_toFinset_sum _ hFinite,
      finsum_mem_eq_finite_toFinset_sum _ hFinite, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [eval_derivative_legendre2]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, legendreA2Coeff]
    simp only [hA, hxF T hT, hLFEq]
  have hSumEq : (secondSumF : ℂ) = subgroupCubicMoment l sameValueAt := by
    rw [hSecondSumFDef, WeightedMaximum, subgroupCubicMoment, finsum_mem_eq_finite_toFinset_sum _ hFinite,
      finsum_mem_eq_finite_toFinset_sum _ hFinite, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [eval_derivative_legendre2, eval_legendre_cubic]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, legendreA2Coeff]
    simp only [hA, hxF T hT, hLFEq]
  set rImage : Fin 3 → F := fun i => φ (r i) with hrMap
  have hR : IsTranslationBound lF sumF secondSumF rImage := by
    refine ⟨?_, ?_, ?_⟩
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, legendreA2Coeff]
      simp only [hA, hrMap, hφ, hLFEq]
      have h := coeffData
      simp only [legendreA2Coeff] at h
      linear_combination -h
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, legendreA2Coeff]
      simp only [hA, hrMap, hφ, hLFEq, hSumFCast]
      linear_combination -hc1
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, legendreA2Coeff]
      simp only [hA, hrMap, hφ, hLFEq, hSumFCast, hSumEq]
      have h := hc0
      simp only [legendreA2Coeff] at h
      linear_combination -h
  have hThetaNe : coefficientVector4 l1 r ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hThetaApply := CyclicIsogenyBounds.G.normalized_log_height_map2 K1 F φ (Fin 9) (coefficientVector4 l1 r) hThetaNe
  have hThetaMap : (fun i => φ (coefficientVector4 l1 r i)) = coefficientVector4 lF rImage := by
    funext i
    fin_cases i <;> simp [coefficientVector4, hrMap, hLevelDef]
  rw [hThetaMap] at hThetaApply
  rw [← hThetaApply, ← (CyclicIsogenyBounds.G.affine_height_map K1 F φ l1), ← hValueEqN]
  set N : ℕ := legendreSubgroupCard l sameValueAt with hDetEq8
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 8 → F := fun i => coefficientVector4 lF rImage i.succ with hy
  have he : coefficientVector4 lF rImage = CyclicIsogenyBounds.G.prependOne y ∘ finSuccEquiv 8 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [CyclicIsogenyBounds.G.prependOne, coefficientVector4]
    | succ j => simp [CyclicIsogenyBounds.G.prependOne, hy]
  rw [he, Height.logHeight_comp_equiv]
  set c : ℝ := 10 ^ 6 * (N : ℝ) ^ 7 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hNCastNe : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : ∀ (v : FinitePlace F) (i : Fin 8),
      v (y i) ≤ max 1 (v lF) ^ 3 * ((v (N : F))⁻¹) ^ 6 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    have hnpos : 0 < v (N : F) := FinitePlace.pos_iff.mpr hNCastNe
    set ι' := (v (N : F))⁻¹ with hι'
    have hOneLeIota : 1 ≤ ι' := (one_le_inv₀ hnpos).mpr (finitePlace_natCast_le_one2 v N)
    have hx : ∀ T ∈ nonzeroSubgroupPoints l sameValueAt, v (toFieldX T) ≤ m * ι' ^ 2 := by
      intro T hT
      obtain ⟨rationalTrace, h1, h2, h3⟩ := hLiftPoint T hT
      have h := finitePlace_torsion_x_bound CyclicIsogenyBounds.C.torsion_x_valuation_bound v hLFNeZero hLFNeOne hn h2 h3
      rw [h1] at h
      rw [hι', inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hX : 1 ≤ m * ι' ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hOneLeIota)
    have hLBound13 : v lF ≤ m * ι' ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeIota))
    obtain ⟨h1, h2⟩ := kernel_sums_le_nonarch v.val (fun x y => v.add_le x y) (finitePlace_natCast_le_one2 v) (nonzeroSubgroupPoints l sameValueAt) hFinite toFieldX lF
      (m * ι' ^ 2) hX hLBound13 hx
    have := root_data_coords_le_nonarch v.val (fun x y => v.add_le x y) (finitePlace_natCast_le_one2 v) hR (m * ι' ^ 2) hX hLBound13 h1 h2 i
    exact this.trans_eq (by ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 8), v (y i) ≤ c * max 1 (v lF) ^ 3 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    set X : ℝ := 15 * (N : ℝ) ^ 2 * m with hXCoordEq
    have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [hXCoordEq]; nlinarith
    have hLBound13 : v lF ≤ X := hlm.trans (by rw [hXCoordEq]; nlinarith)
    have hx : ∀ T ∈ nonzeroSubgroupPoints l sameValueAt, v (toFieldX T) ≤ X := by
      intro T hT
      obtain ⟨rationalTrace, h1, h2, h3⟩ := hLiftPoint T hT
      have h := infinitePlace_torsion_x_bound CyclicIsogenyBounds.C.torsion_x_complex_norm_bound v hLFNeZero hLFNeOne hn h2 h3
      rw [h1] at h
      exact h
    have hcard : ((nonzeroSubgroupPoints l sameValueAt).ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast ncard_nonzero_le_card l sameValueAt
    obtain ⟨h1, h2⟩ := kernel_sums_le_arch v.val (fun k => InfinitePlace.map_natCast v k) (nonzeroSubgroupPoints l sameValueAt) hFinite
      toFieldX lF N X hcard hX hLBound13 hx
    have := root_data_coords_le_arch v.val (fun k => InfinitePlace.map_natCast v k) hR N X hN1 hX hLBound13 h1 h2 i
    refine this.trans ?_
    rw [hXCoordEq, hc]
    have hM3Nonneg : 0 ≤ m ^ 3 := by positivity
    have hN7Nonneg : 0 ≤ (N : ℝ) ^ 7 := by positivity
    nlinarith
  have hG := CyclicIsogenyBounds.G.height_bound_from_local_estimates2 F (Fin 8) y lF 3 6 N c hn hc1 hfin hinf
  have hb1 := CyclicIsogenyBounds.G.log_height_one_eq_degree_mul_affine F lF
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hdPos : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hLogC : Real.log c = Real.log ((10 : ℝ) ^ 6) + 7 * Real.log (N : ℝ) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hL := log_million_le
  have hLogNNonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [hb1] at hG
  push_cast at hG
  rw [div_le_iff₀ hdPos]
  have hm : d * Real.log c ≤ d * (7 * Real.log (N : ℝ) + 143 / 10) :=
    mul_le_mul_of_nonneg_left (by rw [hLogC]; linarith) hdPos.le
  nlinarith [hG, hm]

end

end CyclicIsogenyBounds.PeriodMethod.CubicRootHeights

namespace CyclicIsogenyBounds.PeriodMethod

theorem cubic_root_data_height_bound (hUInput : CyclicIsogenyBounds.PeriodMethod.U.LegendreTorsionCoordinatesAlgebraic) : CyclicIsogenyBounds.PeriodMethod.IsogenyHeightAssembly.CubicRootDataHeightBound :=
  CyclicIsogenyBounds.PeriodMethod.CubicRootHeights.cubic_root_data_height_bound hUInput

end CyclicIsogenyBounds.PeriodMethod
