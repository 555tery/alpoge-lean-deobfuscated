/- Reading edition
Combines two-variable weight estimates and vanishing exponent bounds with weight transfer
and factor membership to place embedded certificate polynomials in the first stage.
-/

import P.PolynomialCriteria.P.PrimeSelectionCertificateFramework

open MvPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace ArithmeticCore.AbcCriteria

private theorem index_weight_eq_sum_indicator_weights2 (p : ℕ) [Fact p.Prime] (n : ℕ) (ω : Fin 2 →
    ℝ) (x : WittMultiIndex (constantDepth 2 n)) :
    indexWeight p ω x = ω 0 * indexWeight p (indicatorWeight2 {0}) x + ω 1 * indexWeight p (indicatorWeight2 {1}) x := by
  simp [indexWeight_eq_sum, Fin.sum_univ_two, indicatorWeight2]

private theorem weighted_sum_le_of_quarter_bounds {t₀ t₁ x₀ x₁ D N : ℝ} (ht₀ : 0 ≤ t₀) (hLeftLeQuarter : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁)
    (hRightLeQuarter : t₁ ≤ 1 / 4) (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 hRightLeQuarter) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 hLeftLeQuarter) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hLeftLeQuarter) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 hRightLeQuarter) (sub_nonneg.2 h₁)]

private theorem degree_balance_subtraction_bound {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + (e + m + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * D - (((e + 1 : ℕ) : ℝ) + m + 1) * (4 * m + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneLeE : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' hOneLeE zero_le_one (by linarith)]

theorem first_stage_implication : FirstStageImplication := by
  intro hU hPD p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [certificateSpace, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, hPAux⟩ := hP
  have hk' : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have hNLeK : (N : ℝ) ≤ k := by
    have : N ≤ k := le_trans (le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left (N + 1) (by positivity))) hk'
    exact_mod_cast this
  have hEmbedWeightOne : embedTwoVariables p K r m P ∈ weightAtMost p _ K 1 k :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 ((hU p K r m).1 1 N P hPN) a ha).trans hNLeK
  have hEmbedWeightTau : embedTwoVariables p K r m P ∈ weightAtMost p _ K τ (stageThreshold D N κ τ 0) := by
    refine (hU p K r m).1 τ _ P (mem_weightAtMost_iff.2 fun a ha => ?_)
    have h1 := mem_weightAtMost_iff.1 hPN a ha
    have h0 := mem_weightAtMost_iff.1 (hPi 0) a ha
    have hMonomialWeightLe := mem_weightAtMost_iff.1 (hPi 1) a ha
    rw [index_weight_eq_sum_indicator_weights2] at h1 ⊢
    rw [stageThreshold]
    exact weighted_sum_le_of_quarter_bounds (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using hMonomialWeightLe)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hEmbedWeightOne, hEmbedWeightTau⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  simp only [null, sup_bot_eq]
  by_cases h0 : weight13 r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (embedTwoVariables p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hEmbedWeightOne
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ (e : ℕ) * D := by
    simp only [weight13] at h0; omega
  have he : 1 ≤ (e : ℕ) := by
    rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have hSuccIndexSpec := hPAux v ((e : ℕ) + 1) (by omega) (by omega)
  have hPartialDerivBound := hPD p K r m N (weight13 r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN hSuccIndexSpec
    (by simpa [weight13] using degree_balance_subtraction_bound hm he hG)
  simpa [stageFactor] using hPartialDerivBound

end ArithmeticCore.AbcCriteria
