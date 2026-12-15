/- Reading edition
Uses prime multiplicities in factorials to bound the sum of log p divided by p over primes
p ≤ n by log n + log 4 for n ≥ 1.
-/

module
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

open Real
open scoped Nat

private lemma div_sub_one_le_factorial_factorization {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (n : ℝ) / p - 1 ≤ ((n !).factorization p : ℝ) := by
  have hn : 1 ≤ n := hp.one_le.trans hpn
  have hlog : Nat.log p n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
  have hfl : (n / p : ℕ) ≤ (n !).factorization p := by
    rw [Nat.factorization_factorial hp hlog]
    have hmem : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    simpa using Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
  have hFloor : ((n / p : ℕ) : ℝ) = ⌊(n : ℝ) / p⌋₊ := by rw [Nat.floor_div_eq_div]
  have h1 : (n : ℝ) / p - 1 < ((n / p : ℕ) : ℝ) := by
    rw [hFloor]
    exact Nat.sub_one_lt_floor _
  exact h1.le.trans (by exact_mod_cast hfl)

private lemma sum_factorization_log_le_log_factorial (n : ℕ) :
    ∑ p ∈ Nat.primesBelow (n + 1), ((n !).factorization p : ℝ) * Real.log p ≤
      Real.log (n ! : ℕ) := by
  have hProdBound : ((n ! : ℕ) : ℝ) =
      ∏ p ∈ (n !).primeFactors, (p : ℝ) ^ ((n !).factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hlog : Real.log ((n ! : ℕ) : ℝ) =
      ∑ p ∈ (n !).primeFactors, ((n !).factorization p : ℝ) * Real.log p := by
    rw [hProdBound, Real.log_prod]
    · exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
    · intro p hp
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact pow_ne_zero _ this
  rw [hlog]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    rw [Nat.mem_primesBelow] at hp
    exact Nat.mem_primeFactors.mpr
      ⟨hp.2, Nat.dvd_factorial hp.2.pos (Nat.lt_succ_iff.mp hp.1), Nat.factorial_ne_zero n⟩
  · intro p hp _
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)

theorem sum_log_div_prime_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hFactor2 : Real.log (n ! : ℕ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    have h0 : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast Nat.factorial_pos n
    exact Real.log_le_log h0 (by exact_mod_cast Nat.factorial_le_pow n)
  have hEstimate48 : ∑ p ∈ Nat.primesBelow (n + 1), Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
    rwa [Chebyshev.theta_eq_sum_primesLE_log] at this
  have hPointwise : ∀ p ∈ Nat.primesBelow (n + 1),
      n * (Real.log p / p) ≤ ((n !).factorization p : ℝ) * Real.log p + Real.log p := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hLogP3 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    have h := div_sub_one_le_factorial_factorization hp.2 (Nat.lt_succ_iff.mp hp.1)
    have : n * (Real.log p / p) = ((n : ℝ) / p - 1) * Real.log p + Real.log p := by
      field_simp
      ring
    rw [this]
    gcongr
  have hsum : n * ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p ≤
      n * (Real.log n + Real.log 4) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ Nat.primesBelow (n + 1), (n : ℝ) * (Real.log p / p)
        ≤ ∑ p ∈ Nat.primesBelow (n + 1),
            (((n !).factorization p : ℝ) * Real.log p + Real.log p) :=
          Finset.sum_le_sum hPointwise
      _ = ∑ p ∈ Nat.primesBelow (n + 1), ((n !).factorization p : ℝ) * Real.log p +
          ∑ p ∈ Nat.primesBelow (n + 1), Real.log p := Finset.sum_add_distrib
      _ ≤ n * Real.log n + Real.log 4 * n :=
          add_le_add ((sum_factorization_log_le_log_factorial n).trans hFactor2) hEstimate48
      _ = n * (Real.log n + Real.log 4) := by ring
  exact le_of_mul_le_mul_left hsum hnpos
