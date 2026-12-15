/- Reading edition
Verifies exponent bounds, nonnegativity and a normalized weight inequality for three-step
sequences whose middle entries use geometric powers.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ArithmeticCore.FixedDegree2

theorem three_step_weight_bounds {H c k' len t₀ g : ℕ} {J : ℝ} (hIndexJ : 0 < J) (hg : 1 ≤ g)
    (hH : H = g * (g + t₀ + 1)) (hk' : 1 ≤ k') (hw : ∀ a < len, H * (H + 2) ^ a ≤ k')
    (hc : c + 1 ≤ k') (γ' v : ℕ → ℝ)
    (hu : ∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ v (3 * a + 1) ∧ v (3 * a + 1) ≤ g * J)
    (hU : ∀ j < 3 * len, j % 3 ≠ 1 → J ≤ v j) :
    ∀ j < 3 * len, (if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) ≤ k' ∧
      0 ≤ (if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + ((t₀ : ℕ) : ℝ)
        else (c : ℝ)) ∧
      (if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + ((t₀ : ℕ) : ℝ)
        else (c : ℝ)) + 1 / k' ≤
        ((if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1 : ℕ) : ℝ) * (v j / J) := by
  intro j hj
  have hCast : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  have hkBound5 : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hCast
  have hkReal : 0 ≤ 1 / (k' : ℝ) := by positivity
  by_cases h1 : j % 3 = 1
  · simp only [h1, ite_true]
    have ha : j / 3 < len := by omega
    obtain ⟨hγ, hlo, hhi⟩ := hu (j / 3) ha
    have hTripleBound3 : 3 * (j / 3) + 1 = j := by omega
    rw [hTripleBound3] at hlo hhi
    refine ⟨hw _ ha, by positivity, ?_⟩
    have hgAux : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hEntropyBound2 : (H : ℝ) = g * (g + t₀ + 1) := by rw [hH]; push_cast; ring
    have hHNonneg : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have hP : (1 : ℝ) ≤ ((H : ℝ) + 2) ^ (j / 3) := one_le_pow₀ (by linarith)
    set P : ℝ := ((H : ℝ) + 2) ^ (j / 3) with hPEq
    have hRatioLower3 : γ' (j / 3) + 1 / g ≤ v j / J := by rw [le_div_iff₀ hIndexJ]; exact hlo
    have hGammaStep : γ' (j / 3) + 1 / g ≤ g := le_of_mul_le_mul_right (hlo.trans hhi) hIndexJ
    have hInv2 : 0 ≤ 1 / (g : ℝ) := by positivity
    have hEvalBound7 : (H : ℝ) * (1 / g) = g + t₀ + 1 := by
      rw [hEntropyBound2]; field_simp
    have hProductAux5 : 0 ≤ (H : ℝ) * P := by positivity
    have pathRayCut : (H : ℝ) * P * (γ' (j / 3) + 1 / g) ≤ (H : ℝ) * P * (v j / J) :=
      mul_le_mul_of_nonneg_left hRatioLower3 hProductAux5
    have hEstimate21 : (H : ℝ) * P * (γ' (j / 3) + 1 / g) = H * P * γ' (j / 3) + P * (g + t₀ + 1) := by
      rw [← hEvalBound7]; ring
    have hd : 0 ≤ (g : ℝ) + t₀ + 1 - γ' (j / 3) := by linarith
    have step3 : 0 ≤ (P - 1) * ((g : ℝ) + t₀ + 1 - γ' (j / 3)) := mul_nonneg (by linarith) hd
    push_cast
    rw [← hPEq]
    nlinarith
  · simp only [h1, ite_false]
    refine ⟨hc, by positivity, ?_⟩
    have hWitness : J ≤ v j := hU j hj h1
    have hRatioLower3 : 1 ≤ v j / J := by rw [le_div_iff₀ hIndexJ]; linarith
    have hc0 : (0 : ℝ) ≤ c := by positivity
    push_cast
    nlinarith

end ArithmeticCore.FixedDegree2
