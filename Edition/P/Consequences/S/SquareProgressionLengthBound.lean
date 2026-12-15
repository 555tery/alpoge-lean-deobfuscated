/- Reading edition
Bounds the length k of an arithmetic progression of coprime terms whose product is a
perfect square, provided the squared last term stays below k³, using factorial and
prime-power estimates.
-/

module
public import P.Consequences.P.PrimitiveRecursivePowerDomination
public import P.Consequences.S.SquareProgressionProductLengthBound

@[expose] public section

namespace ArithmeticResults

open StatementData Polynomial

private theorem factorial_div_sq_half_factorial_pos (k : ℕ) :
    0 < Nat.factorial k / Nat.factorial (k / 2) ^ 2 := by
  refine Nat.div_pos ?_ (by positivity)
  have h1 : Nat.factorial (k / 2) ≤ Nat.factorial (k - k / 2) := Nat.factorial_le (by omega)
  have h2 : Nat.factorial (k / 2) * Nat.factorial (k - k / 2) ≤ Nat.factorial k := by
    have h := Nat.factorial_mul_factorial_dvd_factorial_add (k / 2) (k - k / 2)
    rw [show k / 2 + (k - k / 2) = k by omega] at h
    exact Nat.le_of_dvd (Nat.factorial_pos k) h
  calc Nat.factorial (k / 2) ^ 2 = Nat.factorial (k / 2) * Nat.factorial (k / 2) := sq _
    _ ≤ Nat.factorial (k / 2) * Nat.factorial (k - k / 2) := Nat.mul_le_mul_left _ h1
    _ ≤ Nat.factorial k := h2

private theorem square_progression_prime_power_bound {n d k y : ℕ} (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hy : progressionProduct n d k = y ^ 2) (hH : progressionLastTerm n d k * progressionLastTerm n d k < k ^ 3) :
    progressionProduct n d k * ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ≤
      Nat.factorial k * ((k + 1) * 2 ^ k) * progressionLastTerm n d k ^ Nat.sqrt (progressionLastTerm n d k) := by
  have hS : 0 < smallPrimePowerProduct (progressionLastTerm n d k) :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _
  have hU : 0 < Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) *
      smallPrimePowerProduct (progressionLastTerm n d k) :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (factorial_div_sq_half_factorial_pos k)) hS
  calc _ ≤ Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) *
        smallPrimePowerProduct (progressionLastTerm n d k) :=
        Nat.le_of_dvd hU (square_progression_product_dvd hn hd hnd hy hH)
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (factorial_div_half_factorial_sq_le k))
        (small_prime_power_product_le _)

def squareProgressionLengthBound : ℕ := max (max (powerDominationThreshold 3) (powerDominationThreshold 2))
    (max (powerDominationThreshold 4) 3)

theorem length_lt_bound_of_square_progression {n d k y : ℕ} (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hy : progressionProduct n d k = y ^ 2) (hH : progressionLastTerm n d k * progressionLastTerm n d k < k ^ 3) :
        k < squareProgressionLengthBound := by
  unfold squareProgressionLengthBound
  by_contra hk
  simp only [not_lt, max_le_iff] at hk
  obtain ⟨⟨hk₁, hk₂⟩, hk₃, hk⟩ := hk
  have hU := square_progression_prime_power_bound hn hd hnd hy hH
  have hD : 0 < ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  generalize progressionLastTerm n d k = H at hU hH
  have l₁ := pow_mul_sqrt_pow_lt_larger_pow (show 2 < 3 by norm_num) hk₁ hH
  have l₂ := pow_mul_sqrt_pow_lt_larger_pow (show 1 < 2 by norm_num) hk₂ hH
  have l₃ := pow_mul_sqrt_pow_lt_larger_pow (show 2 < 4 by norm_num) hk₃ hH
  generalize H ^ Nat.sqrt H = T at hU l₁ l₂ l₃
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hfac : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
  have hm : 0 < Nat.factorial m := Nat.factorial_pos m
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | hd₃
  · by_cases hnk : m + 1 < n
    · have hP : progressionProduct n 1 (m + 1) ≤ Nat.factorial (m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T :=
        le_trans (Nat.le_mul_of_pos_right _ hD) hU
      have hc : Nat.centralBinom (m + 1) ≤ (m + 1 + 1) * 2 ^ (m + 1) * T := by
        have h := le_trans (factorial_mul_centralBinom_le_progProd hnk) hP
        rw [mul_assoc (Nat.factorial _)] at h
        exact le_of_mul_le_mul_left h (Nat.factorial_pos _)
      have h4 : 4 ^ (m + 1) ≤ 64 * (m + 1 + 1) ^ 4 * 2 ^ (m + 1) * T := by
        calc 4 ^ (m + 1) ≤ (2 * (m + 1) + 1) * Nat.centralBinom (m + 1) :=
              Nat.four_pow_le_two_mul_add_one_mul_centralBinom (m + 1)
          _ ≤ (2 * (m + 1) + 1) * ((m + 1 + 1) * 2 ^ (m + 1) * T) := Nat.mul_le_mul_left _ hc
          _ = ((2 * (m + 1) + 1) * (m + 1 + 1)) * (2 ^ (m + 1) * T) := by ring
          _ ≤ 64 * (m + 1 + 1) ^ 4 * (2 ^ (m + 1) * T) := Nat.mul_le_mul_right _ (by nlinarith)
          _ = _ := by ring
      exact absurd (lt_of_le_of_lt h4 l₃) (lt_irrefl _)
    · exact consecutive_product_ne_perfect_pow hn (not_lt.1 hnk) (by omega) le_rfl hy
  · have h2 : ∏ p ∈ (2 : ℕ).primeFactors, p ^ (Nat.factorial (m + 1)).factorization p =
        2 ^ (Nat.factorial (m + 1)).factorization 2 := by
      rw [Nat.prime_two.primeFactors, Finset.prod_singleton]
    rw [h2] at hU
    have hLow4 := pow_mul_factorial_le_progProd 2 (m + 1) hn
    rw [Nat.add_sub_cancel] at hLow4
    have htwo := two_pow_le_two_adic_factorial (m + 1)
    generalize (Nat.factorial (m + 1)).factorization 2 = f at hU htwo
    have h5 : 2 ^ m * Nat.factorial m * 2 ^ f ≤
        (m + 1) * Nat.factorial m * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      rw [← hfac]; exact le_trans (Nat.mul_le_mul_right _ hLow4) hU
    have h6 : 2 ^ m * 2 ^ f ≤ (m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      refine le_of_mul_le_mul_left ?_ hm
      calc Nat.factorial m * (2 ^ m * 2 ^ f) = 2 ^ m * Nat.factorial m * 2 ^ f := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    have h7 : 2 ^ (m + 1) * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * (64 * (m + 1 + 1) ^ 4 * 1 ^ (m + 1) * T) := by
      calc 2 ^ (m + 1) * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * (2 * (m + 1 + 1) * 2 ^ f) :=
            Nat.mul_le_mul_left _ htwo
        _ = 4 * (m + 1 + 1) * (2 ^ m * 2 ^ f) := by ring
        _ ≤ 4 * (m + 1 + 1) * ((m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T) := Nat.mul_le_mul_left _ h6
        _ = 2 ^ (m + 1) * ((4 * (m + 1) * (m + 1 + 1) ^ 2) * T) := by ring
        _ ≤ 2 ^ (m + 1) * (64 * (m + 1 + 1) ^ 4 * 1 ^ (m + 1) * T) := by
          rw [one_pow, mul_one]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith))
    have hAuxBound := le_of_mul_le_mul_left h7 (by positivity)
    exact absurd (lt_of_le_of_lt hAuxBound l₂) (lt_irrefl _)
  · have hLow4 := pow_mul_factorial_le_progProd d (m + 1) hn
    rw [Nat.add_sub_cancel] at hLow4
    have h3 : 3 ^ m * Nat.factorial m ≤ (m + 1) * Nat.factorial m * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      rw [← hfac]
      calc 3 ^ m * Nat.factorial m ≤ d ^ m * Nat.factorial m :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd₃ m)
        _ ≤ progressionProduct n d (m + 1) := hLow4
        _ ≤ _ := le_trans (Nat.le_mul_of_pos_right _ hD) hU
    have h4 : 3 ^ m ≤ (m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      refine le_of_mul_le_mul_left ?_ hm
      calc Nat.factorial m * 3 ^ m = 3 ^ m * Nat.factorial m := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h5 : 3 ^ (m + 1) ≤ 64 * (m + 1 + 1) ^ 4 * 2 ^ (m + 1) * T := by
      calc 3 ^ (m + 1) = 3 * 3 ^ m := by ring
        _ ≤ 3 * ((m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T) := Nat.mul_le_mul_left _ h4
        _ = (3 * (m + 1) * (m + 1 + 1)) * (2 ^ (m + 1) * T) := by ring
        _ ≤ 64 * (m + 1 + 1) ^ 4 * (2 ^ (m + 1) * T) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
    exact absurd (lt_of_le_of_lt h5 l₁) (lt_irrefl _)

end ArithmeticResults
