/- Reading edition
Shows that once an iterate of z ↦ 4z/(1 + z)² exceeds 2 · 16ᵈ in modulus, the next d
iterates stay within that bound.
-/

import P.Arithmetic.A.AbcHeightStatementsAndReductions

noncomputable section
namespace ArithmeticCore.F

lemma quad_norm_mul_norm_le_of_large (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖complexQuadMap X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖complexQuadMap X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold complexQuadMap
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma quad_norm_le_of_small (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖complexQuadMap Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖complexQuadMap Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold complexQuadMap
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have hNormNonneg8 : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith

lemma iterate_norm_mul_norm_le_pow (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖complexQuadMap^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have hOneLePow18 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using quad_norm_mul_norm_le_of_large X (by linarith)
  | succ m ih =>
    intro hm
    have hIH := ih (by omega)
    set Y := complexQuadMap^[m + 1] X with hYDef
    have house_pow_le2 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hNormPos17 : 0 < ‖X‖ := by linarith
    have hNormNonneg8 : 0 ≤ ‖Y‖ := norm_nonneg Y
    have hYSmall : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hIterSucc : complexQuadMap^[m + 1 + 1] X = complexQuadMap Y := by
      rw [Function.iterate_succ_apply']
    rw [hIterSucc]
    have := quad_norm_le_of_small Y hYSmall
    calc ‖complexQuadMap Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

theorem iterate_return_bound : IterateReturnBound := by
  intro d z i j hij hStartProp hEndProp
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := complexQuadMap^[i] z with hDef8
  have hb := iterate_norm_mul_norm_le_pow d X hEndProp m hm
  have hOneLePow18 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have house_pow_le2 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have hNormPos17 : 0 < ‖X‖ := by linarith
  have hNormNonneg8 : 0 ≤ ‖complexQuadMap^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith

end ArithmeticCore.F
