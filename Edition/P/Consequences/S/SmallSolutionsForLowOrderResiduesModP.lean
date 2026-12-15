/- Reading edition
Shows that if a modulo p is not ±1 but has a small power equal to ±1, and d ≡ a·d′ with
16d⁴ and 16d′⁴ at most p, then both d and d′ vanish.
-/

module

public import Mathlib

@[expose] public section

namespace ArithmeticResults

private lemma eq_zero_of_dvd_small {p : ℕ} [Fact p.Prime] {F : ℤ} (hF : (F : ZMod p) = 0) (h0 : 0 ≤ F)
    (hlt : 16 * F ≤ 5 * p) : F = 0 := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdvd : (p : ℤ) ∣ F := (ZMod.intCast_zmod_eq_zero_iff_dvd F p).1 hF
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt h0 (by linarith) hdvd

private lemma sq_le_pow_four (x : ℤ) : x ^ 2 ≤ x ^ 4 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have : 0 < x ^ 2 := by positivity
    nlinarith

private lemma low_order_cyclotomic_factor_eq_zero {p : ℕ} [Fact p.Prime] {a : ZMod p} (hA7 : a ≠ 1) (haAux6 : a ≠ -1)
    (hn : ∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) :
    a ^ 2 + 1 = 0 ∨ a ^ 2 + a + 1 = 0 ∨ a ^ 2 - a + 1 = 0 ∨ a ^ 4 + 1 = 0 ∨
      a ^ 4 + a ^ 3 + a ^ 2 + a + 1 = 0 ∨ a ^ 4 - a ^ 3 + a ^ 2 - a + 1 = 0 := by
  have h1 : a - 1 ≠ 0 := sub_ne_zero.2 hA7
  have h2 : a + 1 ≠ 0 := by
    intro h; exact haAux6 (eq_neg_of_add_eq_zero_left h)
  obtain ⟨n, hn, h⟩ := hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨hn1, hFifthPowerBound⟩ := hn
  interval_cases n
  · rcases h with h | h
    · exact absurd (by rw [pow_one] at h; exact h) hA7
    · exact absurd (by rw [pow_one] at h; exact h) haAux6
  · rcases h with h | h
    · have : (a - 1) * (a + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h1
      · exact absurd h' h2
    · left; linear_combination h
  · rcases h with h | h
    · have : (a - 1) * (a ^ 2 + a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inl ((mul_eq_zero.1 this).resolve_left h1))
    · have : (a + 1) * (a ^ 2 - a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inr (Or.inl ((mul_eq_zero.1 this).resolve_left h2)))
  · rcases h with h | h
    · have : ((a - 1) * (a + 1)) * (a ^ 2 + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' h1
        · exact absurd h'' h2
      · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination h))))
  · rcases h with h | h
    · have : (a - 1) * (a ^ 4 + a ^ 3 + a ^ 2 + a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((mul_eq_zero.1 this).resolve_left h1)))))
    · have : (a + 1) * (a ^ 4 - a ^ 3 + a ^ 2 - a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((mul_eq_zero.1 this).resolve_left h2)))))

theorem small_ints_zero_of_low_order_ratio (p : ℕ) [Fact p.Prime] (a : ZMod p) (hA7 : a ≠ 1)
    (haAux6 : a ≠ -1) (hn : ∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) (d d' : ℤ)
    (hd : (d : ZMod p) = a * d') (h1 : 16 * d ^ 4 ≤ p) (h2 : 16 * d' ^ 4 ≤ p) :
    d = 0 ∧ d' = 0 := by
  have hsq := sq_le_pow_four d
  have hSqrtNonneg := sq_le_pow_four d'
  have e2 := sq_nonneg (d ^ 2 - d' ^ 2)
  have e3 := sq_nonneg (d + d')
  have hEstimate12 := sq_nonneg (d - d')
  rcases low_order_cyclotomic_factor_eq_zero hA7 haAux6 hn with h | h | h | h | h | h
  · have hF : (((d ^ 2 + d' ^ 2 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 2 * h
    have := eq_zero_of_dvd_small hF (by positivity) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 2 + d * d' + d' ^ 2 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 2 * h
    have := eq_zero_of_dvd_small hF (by nlinarith) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 2 - d * d' + d' ^ 2 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 2 * h
    have := eq_zero_of_dvd_small hF (by nlinarith) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 4 + d' ^ 4 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 4 * h
    have := eq_zero_of_dvd_small hF (by positivity) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2), sq_nonneg d,
      sq_nonneg d']
  · have hF : (((d ^ 4 + d ^ 3 * d' + d ^ 2 * d' ^ 2 + d * d' ^ 3 + d' ^ 4 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 4 * h
    have hpos : 0 ≤ (d + d') ^ 2 * (d ^ 2 + d' ^ 2) := by positivity
    have := eq_zero_of_dvd_small hF (by nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2)])
      (by nlinarith [sq_nonneg (d ^ 2 - d * d'), sq_nonneg (d' ^ 2 - d * d'),
        sq_nonneg (d ^ 2 + d * d'), sq_nonneg (d' ^ 2 + d * d')])
    constructor <;> nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2), sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 4 - d ^ 3 * d' + d ^ 2 * d' ^ 2 - d * d' ^ 3 + d' ^ 4 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 4 * h
    have hpos : 0 ≤ (d - d') ^ 2 * (d ^ 2 + d' ^ 2) := by positivity
    have := eq_zero_of_dvd_small hF (by nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2)])
      (by nlinarith [sq_nonneg (d ^ 2 - d * d'), sq_nonneg (d' ^ 2 - d * d'),
        sq_nonneg (d ^ 2 + d * d'), sq_nonneg (d' ^ 2 + d * d')])
    constructor <;> nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2), sq_nonneg d, sq_nonneg d']

end ArithmeticResults
