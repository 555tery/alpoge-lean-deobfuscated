/- Reading edition
Derives positivity, power comparisons, inverse scale identities, and explicit bounds for
auxiliary parameters from the numerical value context hypotheses.
-/

import P.Arithmetic.V.ValueContextAndTransvectionHypotheses

noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling.ValueContext.Admissible6
open AuxiliaryTheory

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ValueContext d n} (h : K.Admissible6)
include h

theorem hundred_le_q_real2 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.Q_lower_bound
theorem one_le_q_real : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.hundred_le_q_real2
theorem qpow_pos : (0 : ℝ) < K.Q := one_pos.trans_le h.one_le_q_real
theorem n_le_q_real2 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.scaled_linear_term_le_fourth_pow
theorem prime_pow_real_pos (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.qpow_pos i
theorem one_le_lam_pow (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.one_le_q_real
theorem pow_mono2 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j := pow_le_pow_right₀ h.one_le_q_real hij
theorem hundred_mul_q_pow_le_of_lt_real {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i := mul_le_mul_of_nonneg_right h.hundred_le_q_real2 (h.prime_pow_real_pos i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.pow_mono2 hij
theorem hundred_mul_q_pow_le_of_lt {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by exact_mod_cast h.hundred_mul_q_pow_le_of_lt_real hij
theorem one_le_q_pow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.one_le_lam_pow i
theorem eventually_one_le_J : 1 ≤ K.J := (h.one_le_lam_pow 60).trans h.powerBound3
theorem j_pos : 0 < K.J := one_pos.trans_le h.eventually_one_le_J
theorem eventually_one_le_lam : 1 ≤ K.lam := (h.one_le_lam_pow 60).trans h.logEventually
theorem eventually_lam_pos : 0 < K.lam := one_pos.trans_le h.eventually_one_le_lam
theorem hundred_mul_div_pow_le_of_lt {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.prime_pow_real_pos j) (h.prime_pow_real_pos i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.hundred_mul_q_pow_le_of_lt_real hij) hx
theorem q_pow_mul_div_q_pow_of_eq_add (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.prime_pow_real_pos a).ne'
  have h₂ := (h.prime_pow_real_pos i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem inv_log_pow_eq_div (i : ℕ) : K.invLogPow i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem inv_log_pow_zero : K.invLogPow 0 = K.lam := by rw [inv_log_pow_eq_div, pow_zero, div_one]
theorem errorBound_pos (i : ℕ) : 0 < K.invLogPow i := div_pos h.eventually_lam_pos (h.prime_pow_real_pos i)
theorem errorBound_antitone {i j : ℕ} (hij : i ≤ j) : K.invLogPow j ≤ K.invLogPow i :=
  div_le_div_of_nonneg_left h.eventually_lam_pos.le (h.prime_pow_real_pos i) (h.pow_mono2 hij)
theorem hundred_mul_inv_log_pow_le_of_lt {i j : ℕ} (hij : i < j) : 100 * K.invLogPow j ≤ K.invLogPow i := h.hundred_mul_div_pow_le_of_lt h.eventually_lam_pos.le hij
theorem q_pow_mul_inv_log_pow_of_eq_add {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.invLogPow j = K.invLogPow i := h.q_pow_mul_div_q_pow_of_eq_add _ e
theorem q_mul_inv_log_pow_succ (i : ℕ) : K.Q * K.invLogPow (i + 1) = K.invLogPow i := by simpa using h.q_pow_mul_inv_log_pow_of_eq_add (a := 1) (i := i) rfl
omit h in
theorem inv_log_pow_mul_inv_log_pow (i j : ℕ) : K.invLogPow i * K.invLogPow j = K.invLogPow (i + j) * K.lam := by
  simp only [inv_log_pow_eq_div, pow_add]
  ring
theorem one_le_inv_log_pow_of_le_sixty {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.invLogPow i :=
  le_trans ((one_le_div (h.prime_pow_real_pos 60)).2 h.logEventually) (h.errorBound_antitone hi)
theorem l_pos : 0 < K.L := div_pos h.j_pos (h.prime_pow_real_pos 13)
theorem q_pow_thirteen_mul_l_eq_j : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.prime_pow_real_pos 13).ne'
omit h in
theorem l_mul_inv_log_pow (i : ℕ) : K.L * K.invLogPow i = K.invLogPow (i + 13) * K.J := by
  simp only [inv_log_pow_eq_div, ValueContext.L, pow_add]
  ring
theorem translate_witt_le_one : K.S.translateWitt ≤ 1 := h.tr.1.trans ((div_le_one (h.prime_pow_real_pos 60)).2 (h.one_le_lam_pow 60))
theorem eta_le_one : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.prime_pow_real_pos 60)).2 (h.one_le_lam_pow 60))
theorem d_zero_pos : 0 < K.D₀ := h.j_pos.trans_le h.low.2.2.1
theorem mu_nonneg : 0 ≤ K.μ := h.levelBounds3.1.trans h.levelBounds3.2.1
theorem q_pow_twenty_mul_j_le_mu2 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.prime_pow_real_pos 20).le).trans h.levelBounds3.2.2).trans
    (mul_le_of_le_one_left h.mu_nonneg h.eta_le_one)
theorem one_le_mu : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.one_le_lam_pow 20) h.eventually_one_le_J).trans h.q_pow_twenty_mul_j_le_mu2
theorem lt_card_of_le_q_pow_mul_mu {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.W.card := hx.trans_lt h.width_params_exist
theorem rho_one_le_and_coe : 1 ≤ K.ρ := by exact_mod_cast h.eventually_one_le_lam.trans h.low.2.2.2
theorem sig_sq_eq_kappa_prime : K.sig ^ 2 = K.S.κ' := Real.sq_sqrt (K.S.kappa_nonneg3.trans h.ackermannBound2.2.1)
theorem sig_bounds_in_terms_of_lam : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.eventually_lam_pos
  obtain ⟨h₁, h₂, h₃⟩ := h.ackermannBound2
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem sig_pos : 0 < K.sig := lt_of_lt_of_le (by linarith [h.eventually_lam_pos]) h.sig_bounds_in_terms_of_lam.1
theorem n_mul_kappa_le_two_fifths_mul_q_mul_lam_sq : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.n_le_q_real2 (h.ackermannBound2.2.1.trans h.ackermannBound2.2.2) K.S.kappa_nonneg3 h.qpow_pos.le
    _ = _ := by ring
theorem ceil_inv_log_pow_four_bounds : K.invLogPow 4 ≤ (⌈K.invLogPow 4⌉₊ : ℝ) ∧ (⌈K.invLogPow 4⌉₊ : ℝ) ≤ 2 * K.invLogPow 4 ∧ 0 < ⌈K.invLogPow 4⌉₊ ∧ ⌈K.invLogPow 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.errorBound_pos 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.errorBound_pos 4).le, h.one_le_inv_log_pow_of_le_sixty (i := 4) (by norm_num)]
  · exact ((h.errorBound_antitone (Nat.zero_le 4)).trans_eq inv_log_pow_zero).trans h.low.2.2.2

end ArithmeticCore.E.InfiniteDepthScaling.ValueContext.Admissible6
