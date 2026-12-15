/- Reading edition
Converts a radical estimate into an explicit exponent bound for sparse-digit powers using
invariance of the radical under positive powers and a binary logarithm estimate.
-/

module
public import P.Consequences.S.SparseDigitRadicalAndPowerBounds

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma naturalRadical_pow {y q : ℕ} (hq : q ≠ 0) : abcRadical (y ^ q) = abcRadical y := by
  unfold abcRadical
  rw [Nat.primeFactors_pow y hq]

private lemma naturalRadical_le_self2 {y : ℕ} (hy : y ≠ 0) : abcRadical y ≤ y :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.prod_primeFactors_dvd y)

private lemma one_le_naturalRadical2 (y : ℕ) : 1 ≤ abcRadical y :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma exponent_lt_of_pow_le_mul_pow {y q K D : ℕ} (hy : 2 ≤ y) (h : y ^ q ≤ D * y ^ K) :
    q < K + Nat.log 2 D + 1 := by
  have hD : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hTwo2 : 2 ^ (Nat.log 2 D + 1) ≤ y ^ (Nat.log 2 D + 1) := Nat.pow_le_pow_left hy _
  have hyAux : 0 < y ^ K := pow_pos (by omega) K
  have hlt : y ^ q < y ^ (K + Nat.log 2 D + 1) := by
    calc y ^ q ≤ D * y ^ K := h
      _ < y ^ (Nat.log 2 D + 1) * y ^ K :=
          Nat.mul_lt_mul_of_pos_right (hD.trans_le hTwo2) hyAux
      _ = y ^ (K + Nat.log 2 D + 1) := by rw [← pow_add]; ring_nf
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

theorem sparse_digit_power_of_radical : SparseDigitPowerOfRadical := by
  intro κ C hR g hg k N y q hcop hEAux5 hy hN
  rcases Nat.eq_zero_or_pos q with hq | hq
  · omega
  have hy0 : y ≠ 0 := by omega
  have hNBound : 0 < N := by rw [hN]; exact pow_pos (by omega) q
  have hb := hR g hg k N hNBound hcop hEAux5
  rw [hN, naturalRadical_pow hq.ne'] at hb
  have hbAux : y ^ q ≤ C g k * abcRadical y ^ κ g k := by exact_mod_cast hb
  have hle : C g k * abcRadical y ^ κ g k ≤ max (C g k) 1 * y ^ max (κ g k) 1 :=
    Nat.mul_le_mul (le_max_left _ _)
      ((Nat.pow_le_pow_right (one_le_naturalRadical2 y) (le_max_left _ _)).trans
        (Nat.pow_le_pow_left (naturalRadical_le_self2 hy0) _))
  exact (exponent_lt_of_pow_le_mul_pow hy (hbAux.trans hle)).le

end ArithmeticResults
