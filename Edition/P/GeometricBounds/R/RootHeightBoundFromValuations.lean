/- Reading edition
Combines an elementary linear inequality eliminating a dominated error term with
pair-score and valuation-bound hypotheses to prove the root-height bound proposition.
-/

import P.GeometricBounds.S.SuperellipticHeightReductionChain

noncomputable section

namespace ArithmeticCore.MilnorWood2.Curves2

open NumberField Height Module Polynomial
open ArithmeticModel
open ArithmeticCore.MilnorWood2.ArithmeticModel

namespace root_height_bound_of_valuation_bounds

theorem sub_le_of_coupled_linear_bounds {x y S B₀ c e μ t : ℝ} (ht : 0 < t) (htLower : t ≤ 1) (hc : c = 1 - t)
    (he : e = μ * t / 4) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + e) * (S + y) + B₀) (hyx : y ≤ c * x) :
    x - y ≤ (1 + 7 * μ / 12) * S + 2 * |B₀| := by
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hB : B₀ ≤ |B₀| := le_abs_self B₀
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  have h1 : c * x ≤ c * ((1 + e) * (S + y) + B₀) := mul_le_mul_of_nonneg_left hx hc0
  have h2 : c * (1 + e) ≤ 1 - 3 * t / 4 := by
    rw [hc, he]; nlinarith [mul_pos hμ0 ht, mul_nonneg (mul_nonneg hμ0.le ht.le) ht.le]
  have h3 : c * B₀ ≤ |B₀| := by
    calc c * B₀ ≤ c * |B₀| := mul_le_mul_of_nonneg_left hB hc0
      _ ≤ 1 * |B₀| := mul_le_mul_of_nonneg_right hc1 hB0
      _ = |B₀| := one_mul _
  have hSum7 : 0 ≤ S + y := by linarith
  have h4 : c * (1 + e) * (S + y) ≤ (1 - 3 * t / 4) * (S + y) :=
    mul_le_mul_of_nonneg_right h2 hSum7
  have h5 : y ≤ (1 - 3 * t / 4) * (S + y) + |B₀| := by nlinarith
  have h6 : 3 * t / 4 * y ≤ S + |B₀| := by nlinarith [mul_nonneg ht.le hS]
  have h7 : e * y ≤ μ / 3 * (S + |B₀|) := by
    have : e * y = μ / 3 * (3 * t / 4 * y) := by rw [he]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h6 (by linarith)
  have hAuxBound : e ≤ μ / 4 := by rw [he]; nlinarith
  have hGrowth : e * S ≤ μ / 4 * S := mul_le_mul_of_nonneg_right hAuxBound hS
  have hAux2 : μ / 3 * |B₀| ≤ |B₀| := by nlinarith
  nlinarith

end root_height_bound_of_valuation_bounds

theorem root_height_bound_of_valuation_bounds : SuperellipticBoundOfPolynomialRootBound := by
  intro hConeBase hCB hCMul hDiv d m r hMulLe hdm ε hε
  have hCubeLe2 : 3 ≤ d := by
    by_contra h
    have h' : d - 2 = 0 := by omega
    rw [h'] at hdm
    simp at hdm
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have hDistLe5 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hCubeLe2
    linarith
  have hMBound2 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (d : ℝ) < m * ((d : ℝ) - 2) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hdm
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  set c : ℝ := (d : ℝ) / (m * ((d : ℝ) - 2)) with hcDef
  have hc1 : c < 1 := by rw [hcDef, div_lt_one (by positivity)]; exact hlt
  have hc0 : 0 ≤ c := by positivity
  set t : ℝ := 1 - c with htDef
  have ht : 0 < t := by linarith
  have htLower : t ≤ 1 := by linarith
  set μ : ℝ := min ε 1 with hMuDef2
  have hμ0 : 0 < μ := lt_min hε one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have hMuLe4 : μ ≤ ε := min_le_left _ _
  set e : ℝ := μ * t / 4 with heDef2
  have he : 0 < e := by positivity
  obtain ⟨B₀, hB₀⟩ := hDiv d r e he
  refine ⟨2 * |B₀|, ?_⟩
  intro F E _ _ _ _ _ hr f α hinj hMapEq12
  have hD := hB₀ F E hr f α hinj hMapEq12
  have hL := hCMul F E d m f α hCubeLe2 hMulLe hinj hMapEq12
  obtain ⟨hiso, -, hk⟩ := hCB E d α hCubeLe2 hinj
  have hkReal : 0 ≤ localPairScore α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (hConeBase.1 F {w | ¬HasTwistedGoodReduction m f w} {w | ¬HasTwistedGoodReduction m f w}).1
  have hDiscr3 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + ε) *
        (primeSum2 {w | ¬HasTwistedGoodReduction m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with hnDef
    set S : ℝ := primeSum2 {w | ¬HasTwistedGoodReduction m f w} + Real.log |(NumberField.discr F : ℝ)|
      with hSDef
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ localPairScore α / m / n := by positivity
    have hx : diffHeight2 α / n ≤ (1 + e) * (S + localPairScore α / m / n) + B₀ := by
      have : primeSum2 {w | ¬HasGoodReductionAt4 f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + localPairScore α / m / n := by rw [hSDef]; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + e)
      linarith
    have hyx : localPairScore α / m / n ≤ c * (diffHeight2 α / n) := by
      have h1 : localPairScore α ≤ d * diffHeight2 α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ hDistLe5]; linarith
      have h2 : localPairScore α / m / n ≤ d * diffHeight2 α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hMBound2.le) hn.le
      calc localPairScore α / m / n ≤ d * diffHeight2 α / ((d : ℝ) - 2) / m / n := h2
        _ = c * (diffHeight2 α / n) := by
          rw [hcDef]; field_simp
    have key := root_height_bound_of_valuation_bounds.sub_le_of_coupled_linear_bounds ht htLower
        (by rw [htDef]; ring) heDef2 hμ0 hμ1 hy hS
      hx hyx
    have hfin : (1 + 7 * μ / 12) * S ≤ (1 + ε) * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS
    rw [sub_div]
    linarith

end ArithmeticCore.MilnorWood2.Curves2
