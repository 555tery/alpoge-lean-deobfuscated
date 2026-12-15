/- Reading edition
Computes the Legendre discriminant and c4 invariant, then combines local absolute value
estimates to bound the parameter height by the j-invariant height plus ten.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework
import P.AdditionalResults.L.LocalAndGlobalPolynomialHeightBounds
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod

open NumberField Height IntermediateField

noncomputable section

namespace HeightReduction

theorem legendre_abs_bound_nonarchimedean {F : Type*} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hna : ∀ x y : F, w (x + y) ≤ max (w x) (w y)) (l J : F)
    (hIndexJ : J * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3) :
    w l ≤ max 1 (w J) ^ 1 * ((w ((2 : ℕ) : F))⁻¹) ^ 4 := by
  set t := w l with ht
  set q := w ((2 : ℕ) : F) with hq
  have hqPos : 0 < q := w.pos (by exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0))
  have hqLe : q ≤ 1 := by
    have h := hna 1 1
    rw [map_one, max_self] at h
    rw [hq]
    convert h using 2
    push_cast; ring
  have hM1 : 1 ≤ max 1 (w J) := le_max_left _ _
  have hInvGe : 1 ≤ q⁻¹ := one_le_inv₀ hqPos |>.mpr hqLe
  rcases le_or_gt t 1 with h1 | h1
  · calc t ≤ 1 := h1
      _ ≤ max 1 (w J) ^ 1 * (q⁻¹) ^ 4 := by
        rw [pow_one]
        exact one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hInvGe)
  have hNeZero33 : w (l - 1) ≤ t := by
    have h := hna l (-1)
    rw [map_neg_eq_map, map_one, ← sub_eq_add_neg] at h
    exact h.trans (max_le le_rfl h1.le)
  have hX : t ^ 2 ≤ w (l ^ 2 - l + 1) := by
    have h := hna (l ^ 2 - l + 1) (l - 1)
    rw [show l ^ 2 - l + 1 + (l - 1) = l ^ 2 by ring, map_pow] at h
    rcases le_max_iff.mp h with h2 | h2
    · exact h2
    · nlinarith
  have hw := congrArg w hIndexJ
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    show (256 : F) = ((2 : ℕ) : F) ^ 8 by push_cast; norm_num, map_pow] at hw
  rw [← ht, ← hq] at hw
  set X := w (l ^ 2 - l + 1)
  set Y := w (l - 1)
  have hYNonneg : 0 ≤ Y := w.nonneg _
  have htPos : 0 < t := by linarith
  have hwNonneg : 0 ≤ w J := w.nonneg _
  have hqPow : 0 < q ^ 8 := by positivity
  have hCubeLe16 : t ^ 6 ≤ X ^ 3 := by
    calc t ^ 6 = (t ^ 2) ^ 3 := by ring
      _ ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hX 3
  have hA : q ^ 8 * t ^ 6 ≤ w J * t ^ 4 := by
    have hYSqLe2 : Y ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hYNonneg hNeZero33 2
    calc q ^ 8 * t ^ 6 ≤ q ^ 8 * X ^ 3 := mul_le_mul_of_nonneg_left hCubeLe16 hqPow.le
      _ = w J * (t ^ 2 * Y ^ 2) := hw.symm
      _ ≤ w J * (t ^ 2 * t ^ 2) := by gcongr
      _ = w J * t ^ 4 := by ring
  have hB : (t * q ^ 4) ^ 2 ≤ w J := by
    have htPowPos2 : 0 < t ^ 4 := by positivity
    have : (t * q ^ 4) ^ 2 * t ^ 4 ≤ w J * t ^ 4 := by
      calc (t * q ^ 4) ^ 2 * t ^ 4 = q ^ 8 * t ^ 6 := by ring
        _ ≤ w J * t ^ 4 := hA
    exact le_of_mul_le_mul_right this htPowPos2
  have hC : t * q ^ 4 ≤ max 1 (w J) := by
    have hm : w J ≤ max 1 (w J) ^ 2 := by
      have := le_max_right 1 (w J)
      nlinarith
    have h2 : (t * q ^ 4) ^ 2 ≤ max 1 (w J) ^ 2 := hB.trans hm
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h2
  have hq4 : 0 < q ^ 4 := by positivity
  rw [pow_one, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hq4]
  exact hC

theorem legendre_abs_bound_of_map_256 {F : Type*} [Field F] (w : AbsoluteValue F ℝ) (hTwoPowEight : w 256 = 256) (l J : F)
    (hIndexJ : J * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3) :
    w l ≤ 2 * max 1 (w J) ^ 1 := by
  set t := w l with ht
  rw [pow_one]
  have hM1 : 1 ≤ max 1 (w J) := le_max_left _ _
  rcases le_or_gt t 2 with h1 | h1
  · linarith
  have hwLe : w (l - 1) ≤ t + 1 := by
    have h := w.add_le l (-1)
    rw [map_neg_eq_map, map_one, ← sub_eq_add_neg] at h
    exact h
  have hX : t ^ 2 - t - 1 ≤ w (l ^ 2 - l + 1) := by
    have h := w.add_le (l ^ 2 - l + 1) (l - 1)
    rw [show l ^ 2 - l + 1 + (l - 1) = l ^ 2 by ring, map_pow] at h
    linarith
  have hw := congrArg w hIndexJ
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hTwoPowEight] at hw
  rw [← ht] at hw
  set X := w (l ^ 2 - l + 1)
  set Y := w (l - 1)
  have hYNonneg : 0 ≤ Y := w.nonneg _
  have hwNonneg : 0 ≤ w J := w.nonneg _
  have hSqLe : t ^ 2 / 4 ≤ X := by nlinarith
  have hCubeLe16 : (t ^ 2 / 4) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hSqLe 3
  have hYSqLe2 : Y ^ 2 ≤ (3 / 2 * t) ^ 2 := pow_le_pow_left₀ hYNonneg (by linarith) 2
  have hA : 4 * t ^ 6 ≤ w J * (9 / 4 * t ^ 4) := by
    calc 4 * t ^ 6 = 256 * (t ^ 2 / 4) ^ 3 := by ring
      _ ≤ 256 * X ^ 3 := by linarith
      _ = w J * (t ^ 2 * Y ^ 2) := hw.symm
      _ ≤ w J * (t ^ 2 * (3 / 2 * t) ^ 2) := by gcongr
      _ = w J * (9 / 4 * t ^ 4) := by ring
  have htPowPos2 : 0 < t ^ 4 := by positivity
  have hB : t ≤ w J := by
    have : (16 / 9 * t ^ 2) * t ^ 4 ≤ w J * t ^ 4 := by nlinarith
    have h2 := le_of_mul_le_mul_right this htPowPos2
    nlinarith
  linarith [le_max_right 1 (w J)]

theorem j_eq_c4_cube_div_discriminant {R : Type*} [Field R] (E : WeierstrassCurve R) [E.IsElliptic] :
    E.j = E.c₄ ^ 3 / E.Δ := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', div_eq_inv_mul]

theorem legendre_discriminant2 {R : Type*} [Field R] (l : R) : (legendreCurveAt l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp [legendreCurveAt, legendreA2Coeff, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem legendre_c4_2 {R : Type*} [Field R] (l : R) : (legendreCurveAt l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp [legendreCurveAt, legendreA2Coeff, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem legendre_log_height_le_of_j_relation (F : Type) [Field F] [NumberField F] (l J : F)
    (hIndexJ : J * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3) :
    logHeight₁ l ≤ logHeight₁ J + Module.finrank ℚ F * (5 * Real.log 2) := by
  have hfin : ∀ (v : FinitePlace F) (i : Unit), v ((fun _ : Unit => l) i) ≤
      max 1 (v J) ^ 1 * ((v ((2 : ℕ) : F))⁻¹) ^ 4 := fun v _ =>
    legendre_abs_bound_nonarchimedean v.val (fun x y => v.add_le x y) l J hIndexJ
  have hinf : ∀ (v : InfinitePlace F) (i : Unit), v ((fun _ : Unit => l) i) ≤
      2 * max 1 (v J) ^ 1 := by
    intro v _
    have h := CyclicIsogenyBounds.G.HeightEstimates12.infinitePlace_intCast_eq_abs v 256
    have hTwoPowEight : v.val 256 = 256 := by
      have e : ((256 : ℤ) : F) = 256 := by norm_num
      rw [e] at h
      rw [show v.val 256 = v 256 from rfl, h]
      norm_num
    exact legendre_abs_bound_of_map_256 v.val hTwoPowEight l J hIndexJ
  have h := CyclicIsogenyBounds.G.height_bound_from_local_estimates2 F Unit (fun _ => l) J 1 4 2 2 (by norm_num) (by norm_num) hfin hinf
  have hle : logHeight₁ l ≤ logHeight (CyclicIsogenyBounds.G.prependOne (fun _ : Unit => l)) := by
    rw [logHeight₁_eq_logHeight]
    have e : ![l, 1] = CyclicIsogenyBounds.G.prependOne (fun _ : Unit => l) ∘ ![some (), none] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact logHeight_comp_le _ _
  have e2 : Real.log 2 + 4 * Real.log 2 = 5 * Real.log 2 := by ring
  push_cast at h
  nlinarith [h, hle]

end HeightReduction

theorem legendre_affine_height_le_j_add_ten : uniformCountingBound := by
  intro K _ _ W _ l hCurve
  obtain ⟨hBase, hDisc⟩ := hCurve
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  have hΔ : (legendreCurveAt l).Δ ≠ 0 := by
    rw [← hDisc, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (WeierstrassCurve.isUnit_Δ _).ne_zero
  have hDiscOrig := hΔ
  rw [HeightReduction.legendre_discriminant2] at hΔ
  have hlNe : l ≠ 0 := by rintro rfl; apply hΔ; ring
  have hNeZero33 : l - 1 ≠ 0 := by intro h; apply hΔ; rw [h]; ring
  have hj : algebraMap K (AlgebraicClosure K) W.j = 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
    have e1 : (W.baseChange (AlgebraicClosure K)).j = algebraMap K (AlgebraicClosure K) W.j := WeierstrassCurve.map_j _ _
    rw [← e1, ← WeierstrassCurve.variableChange_j (W.baseChange (AlgebraicClosure K)) hBase, HeightReduction.j_eq_c4_cube_div_discriminant,
      hDisc, HeightReduction.legendre_c4_2, HeightReduction.legendre_discriminant2]
    rw [div_eq_div_iff (by rw [← HeightReduction.legendre_discriminant2]; exact hDiscOrig)
      (mul_ne_zero (pow_ne_zero _ hlNe) (pow_ne_zero _ hNeZero33))]
    ring
  have hint : IsIntegral ℚ l := isIntegral_trans (R := ℚ) (A := K) l (Algebra.IsIntegral.isIntegral l)
  let _ : FiniteDimensional ℚ ℚ⟮l⟯ := adjoin.finiteDimensional hint
  let _ : NumberField ℚ⟮l⟯ := {}
  set g := AdjoinSimple.gen ℚ l
  have hg : algebraMap ℚ⟮l⟯ (AlgebraicClosure K) g = l := AdjoinSimple.algebraMap_gen ℚ l
  have hg0 : g ≠ 0 := by
    intro h; apply hlNe; rw [← hg, h, map_zero]
  have hg1 : g - 1 ≠ 0 := by
    intro h; apply hNeZero33; rw [← hg, ← map_one (algebraMap ℚ⟮l⟯ (AlgebraicClosure K)), ← map_sub, h, map_zero]
  set J := 256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)
  have hIndexJ : J * (g ^ 2 * (g - 1) ^ 2) = 256 * (g ^ 2 - g + 1) ^ 3 :=
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ hg1))
  have hJEq : algebraMap ℚ⟮l⟯ (AlgebraicClosure K) J = algebraMap K (AlgebraicClosure K) W.j := by
    rw [hj]
    simp only [J, map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg]
  have hb := HeightReduction.legendre_log_height_le_of_j_relation ℚ⟮l⟯ g J hIndexJ
  have h1 := CyclicIsogenyBounds.G.HeightReduction.affine_height_map_eq_log_div_degree (algebraMap ℚ⟮l⟯ (AlgebraicClosure K)) g
  have h2 := CyclicIsogenyBounds.G.HeightReduction.affine_height_map_eq_log_div_degree (algebraMap ℚ⟮l⟯ (AlgebraicClosure K)) J
  rw [hg] at h1
  rw [hJEq, CyclicIsogenyBounds.G.affine_height_map K (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K)) W.j] at h2
  have hd : (0 : ℝ) < Module.finrank ℚ ℚ⟮l⟯ := by
    have := Module.finrank_pos (R := ℚ) (M := ℚ⟮l⟯); exact_mod_cast this
  have hLogTwoLtOne : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  rw [h1, h2]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

end

end CyclicIsogenyBounds.PeriodMethod
