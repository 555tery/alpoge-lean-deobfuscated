/- Reading edition
Combines a canonical versus naive height difference estimate with auxiliary counting
inputs to bound small multiples, using an elementary inequality k²h ≤ 1 when h < 1/M².
-/

module
public import P.Consequences.H.HeightLowerBoundRoadmap

@[expose] public section

namespace ArithmeticResults

private lemma sq_mul_le_one_of_lt_inv_sq {h : ℝ} {k M : ℕ} (hk : k ≤ M) (hM : 0 < M)
    (hh : h < 1 / ((M : ℝ) ^ 2)) : (k : ℝ) ^ 2 * h ≤ 1 := by
  have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  rcases le_or_gt 0 h with h0 | h0
  · have hkM : (k : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr
    calc (k : ℝ) ^ 2 * h ≤ (M : ℝ) ^ 2 * h := mul_le_mul_of_nonneg_right hkM h0
      _ ≤ (M : ℝ) ^ 2 * (1 / (M : ℝ) ^ 2) := by     gcongr
      _ = 1 := by field_simp
  · have : (k : ℝ) ^ 2 * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
    linarith

theorem small_multiple_bound_of_heights : UniformLowerBoundStep := by
  intro hApprox2 hQuadraticForm hCount A B hD H hH P hP
  set M : ℕ := sevenNinePow (1 + heightDiffConstant * H) + 1 with hMDef
  have hden : ((heightReciprocalConst H : ℕ) : ℝ) = (M : ℝ) ^ 2 := by
    simp [heightReciprocalConst, hMDef]
  rw [hden]
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have hMPos : 0 < M := Nat.succ_pos _
  let f : ℕ → ShortCurvePoint A B := fun k ↦ (k + 1) • P
  have hinj : Function.Injective f := by
    intro a b hab
    have := (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP) hab
    omega
  let s : Finset (ShortCurvePoint A B) := (Finset.range M).image f
  have hcard : s.card = M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hbound : ∀ Q ∈ s, Q.naiveHeight ≤ ((1 + heightDiffConstant * H : ℕ) : ℝ) := by
    intro Q hQ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
    have hkM : k + 1 ≤ M := Finset.mem_range.mp hk
    have hq := hQuadraticForm A B hD P ((k + 1 : ℕ) : ℤ)
    rw [natCast_zsmul] at hq
    have hcan : canonicalHeight4 (f k) ≤ 1 := by
      change canonicalHeight4 ((k + 1) • P) ≤ 1
      rw [hq]
      push_cast
      exact_mod_cast sq_mul_le_one_of_lt_inv_sq (h := canonicalHeight4 P) hkM hMPos hlt
    have hc := hApprox2 A B hD (f k)
    have hab := (abs_le.mp hc).1
    have hHBound : shortCurveHeight A B ≤ (H : ℝ) := hH
    have hAuxBound : (heightDiffConstant : ℝ) = 8 := by norm_num [heightDiffConstant]
    rw [hAuxBound] at hab
    push_cast
    rw [hAuxBound]
    linarith
  have := hCount A B hD (1 + heightDiffConstant * H) s hbound
  omega

end ArithmeticResults
