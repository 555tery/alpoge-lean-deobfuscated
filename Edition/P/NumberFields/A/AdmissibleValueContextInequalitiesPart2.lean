/- Reading edition
Derives power comparisons, decay identities for λ/Qⁱ, bounds on μ and √κ, and estimates
for the ceiling of λ/Q⁴ from admissibility.
-/

import P.NumberFields.P.PrimeFramesAndLayeredValueContexts

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2.ValueContext.Admissible6
open AuxiliaryTheory

variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (h : K.Admissible6)
include h

theorem hundred_le_Q : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.Q_lower_bound
theorem one_le_Q2 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.hundred_le_Q
theorem qpow_pos : (0 : ℝ) < K.Q := one_pos.trans_le h.one_le_Q2
theorem n_le_Q : (n : ℝ) ≤ K.Q := by exact_mod_cast h.scaled_linear_term_le_fourth_pow
theorem prime_pow_real_pos (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.qpow_pos i
theorem one_le_lam_pow (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.one_le_Q2
theorem pow_mono2 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.one_le_Q2 hij
theorem hundred_mul_pow_le_pow {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.hundred_le_Q (h.prime_pow_real_pos i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.pow_mono2 hij
theorem hundred_mul_pow_le_pow_nat {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.hundred_mul_pow_le_pow hij
theorem one_le_Q_pow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.one_le_lam_pow i
theorem eventually_one_le_J : 1 ≤ K.J := (h.one_le_lam_pow 60).trans h.powerBound3
theorem j_pos : 0 < K.J := one_pos.trans_le h.eventually_one_le_J
theorem eventually_one_le_lam : 1 ≤ K.lam := (h.one_le_lam_pow 60).trans h.logEventually
theorem eventually_lam_pos : 0 < K.lam := one_pos.trans_le h.eventually_one_le_lam
theorem hundred_mul_div_pow_le {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤
    x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.prime_pow_real_pos j) (h.prime_pow_real_pos i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.hundred_mul_pow_le_pow hij) hx
theorem Q_pow_mul_div_pow (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) =
    x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.prime_pow_real_pos a).ne'
  have h₂ := (h.prime_pow_real_pos i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem invLogPow_eq (i : ℕ) : K.invLogPow i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem invLogPow_zero : K.invLogPow 0 = K.lam := by rw [invLogPow_eq, pow_zero, div_one]
theorem errorBound_pos (i : ℕ) : 0 < K.invLogPow i := div_pos h.eventually_lam_pos (h.prime_pow_real_pos i)
theorem errorBound_antitone {i j : ℕ} (hij : i ≤ j) : K.invLogPow j ≤ K.invLogPow i :=
  div_le_div_of_nonneg_left h.eventually_lam_pos.le (h.prime_pow_real_pos i) (h.pow_mono2 hij)
theorem hundred_mul_invLogPow_le {i j : ℕ} (hij : i < j) : 100 * K.invLogPow j ≤ K.invLogPow i := h.hundred_mul_div_pow_le h.eventually_lam_pos.le hij
theorem Q_pow_mul_invLogPow {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.invLogPow j = K.invLogPow i :=
  h.Q_pow_mul_div_pow _ e
theorem q_mul_invLogPow_succ (i : ℕ) : K.Q * K.invLogPow (i + 1) = K.invLogPow i := by
  simpa using h.Q_pow_mul_invLogPow (a := 1) (i := i) rfl
omit h in
theorem invLogPow_mul_invLogPow (i j : ℕ) : K.invLogPow i * K.invLogPow j = K.invLogPow (i + j) * K.lam := by
  simp only [invLogPow_eq, pow_add]
  ring
theorem one_le_invLogPow {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.invLogPow i :=
  le_trans ((one_le_div (h.prime_pow_real_pos 60)).2 h.logEventually) (h.errorBound_antitone hi)
theorem L_pos : 0 < K.L := div_pos h.j_pos (h.prime_pow_real_pos 13)
theorem Q_pow_thirteen_mul_L : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.prime_pow_real_pos 13).ne'
omit h in
theorem L_mul_invLogPow (i : ℕ) : K.L * K.invLogPow i = K.invLogPow (i + 13) * K.J := by
  simp only [invLogPow_eq, ValueContext.L, pow_add]
  ring
theorem threshold_le_one : K.S.translateWitt ≤ 1 := h.tr.1.trans ((div_le_one (h.prime_pow_real_pos 60)).2 (h.one_le_lam_pow 60))
theorem eta_le_one : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.prime_pow_real_pos 60)).2 (h.one_le_lam_pow 60))
theorem D_pos2 : 0 < K.D₀ := h.j_pos.trans_le h.low.2.2.1
theorem exceptionalPrimeBound_le_mu : K.S.levelBounds3 ≤ K.μ := (le_mul_of_one_le_left h.levelBounds3.1 (h.one_le_lam_pow 20)).trans
    h.levelBounds3.2.1
theorem mu_nonneg : 0 ≤ K.μ := h.levelBounds3.1.trans h.exceptionalPrimeBound_le_mu
theorem Q_pow_mul_D_le_eta_mul_mu : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.D_pos2.le (h.eventually_one_le_lam.trans h.low.2.2.2))
      (h.prime_pow_real_pos 20).le).trans
    h.levelBounds3.2.2
theorem Q_pow_mul_J_le_mu : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.prime_pow_real_pos 20).le).trans h.Q_pow_mul_D_le_eta_mul_mu).trans
    (mul_le_of_le_one_left h.mu_nonneg h.eta_le_one)
theorem one_le_mu : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.one_le_lam_pow 20) h.eventually_one_le_J).trans
    h.Q_pow_mul_J_le_mu
theorem lt_card_of_le {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.width_params_exist
theorem rho_one_le_and_coe : 1 ≤ K.ρ := by exact_mod_cast h.eventually_one_le_lam.trans h.low.2.2.2
omit h in
theorem sig_sq : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.kappa_nonneg3
theorem sig_bounds : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.eventually_lam_pos
  obtain ⟨h₁, h₂⟩ := h.ackermannBound2
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem sig_pos : 0 < K.sig := lt_of_lt_of_le (by linarith [h.eventually_lam_pos]) h.sig_bounds.1
theorem n_mul_kappa_le2 : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.n_le_Q h.ackermannBound2.2 K.S.kappa_nonneg3 h.qpow_pos.le
    _ = _ := by ring
theorem ceil_invLogPow_bounds : K.invLogPow 4 ≤ (⌈K.invLogPow 4⌉₊ : ℝ) ∧ (⌈K.invLogPow 4⌉₊ : ℝ) ≤ 2 * K.invLogPow 4 ∧ 0 < ⌈K.invLogPow 4⌉₊ ∧
    ⌈K.invLogPow 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.errorBound_pos 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.errorBound_pos 4).le, h.one_le_invLogPow (i := 4) (by norm_num)]
  · exact ((h.errorBound_antitone (Nat.zero_le 4)).trans_eq invLogPow_zero).trans h.low.2.2.2

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2.ValueContext.Admissible6
