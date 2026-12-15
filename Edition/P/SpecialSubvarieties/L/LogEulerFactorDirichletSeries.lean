/- Reading edition
Shows that the Dirichlet series with coefficient 1/k at n = q^k, and zero elsewhere, sums
to −log(1 − q^{−s}) for Re s > 0 and q ≥ 2.
-/

import Mathlib

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem hasSum_lSeries_prime_power_log {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 0 < s.re) :
    HasSum (LSeries.term (fun n ↦ ∑ k ∈ Finset.Icc 1 n, if q ^ k = n then (1 / k : ℂ) else 0) s)
      (-Complex.log (1 - (q : ℂ) ^ (-s))) := by
  set z : ℂ := (q : ℂ) ^ (-s) with hz
  have hqPos : 0 < q := by omega
  have hOneLtQ : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hNormLt : ‖z‖ < 1 := by
    rw [hz, Complex.norm_natCast_cpow_of_pos hqPos]
    exact Real.rpow_lt_one_of_one_lt_of_neg hOneLtQ (by simp only [Complex.neg_re]; linarith)
  have hT := Complex.hasSum_taylorSeries_neg_log hNormLt
  have hinj : Function.Injective (fun k : ℕ ↦ q ^ k) := Nat.pow_right_injective hq
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [LSeries.term_def]
    split_ifs with h0
    · rfl
    · rw [Finset.sum_eq_zero, zero_div]
      intro k _
      rw [ite_eq_right_iff]
      exact fun h ↦ absurd ⟨k, h⟩ hn
  · convert hT using 1
    funext k
    simp only [Function.comp_apply]
    have hPowNe : q ^ k ≠ 0 := pow_ne_zero _ (by omega)
    rw [LSeries.term_of_ne_zero hPowNe]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hqNeOne : q ≠ 1 := by omega
      simp [hqNeOne]
    · have hSumEq : (∑ j ∈ Finset.Icc 1 (q ^ k), if q ^ j = q ^ k then (1 / j : ℂ) else 0)
          = 1 / k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          rw [ite_eq_right_iff]
          exact fun h ↦ absurd (hinj h) hj
        · intro hk'
          exfalso
          apply hk'
          rw [Finset.mem_Icc]
          exact ⟨hk, (Nat.lt_pow_self (by omega)).le⟩
      rw [hSumEq]
      have hCastPow : ((q ^ k : ℕ) : ℂ) ^ s = ((q : ℂ) ^ s) ^ k := by
        rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
      rw [hCastPow, hz, Complex.cpow_neg, inv_pow]
      field_simp

end PairBounds2

end Deduction2
