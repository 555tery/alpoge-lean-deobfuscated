/- Reading edition
Proves that [J¹⁰, 2J¹⁰] contains at least J⁹ primes for J ≥ 361² and derives a prime
selection criterion.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements
import P.PrimeCoordinates.D.DyadicPrimeCountingLowerBound

open scoped BigOperators
noncomputable section

namespace ArithmeticCore.E.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

theorem primeInterval_mem_bounds {J : ℝ} (hIndexJ : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primeInterval J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem card_primeInterval_eq_primeCount (J : ℝ) : (primeInterval J).card = primeDivisors J := by
  unfold primeInterval
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [primeDivisors, Finset.filter_filter, and_self])
    | (simp [primeDivisors, Finset.filter_filter])
    | (congr 1; ext; simp)

end ArithmeticCore.E.Setup2

namespace ArithmeticCore.E.Setup2.isWindowWeight
open ArithmeticCore.E AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

theorem prime_count_lower_bound : primeCountLowerBound := by
  intro J hIndexJ
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hIndexJ
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : AuxiliaryTheory.PrimeCoordinates.InfiniteDepthScaling.dyadicPrimes m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hLowerLtQ, hQLeUpper⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hLowerLtQ)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hQLeUpper
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hJPowLeTwoMulM : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (AuxiliaryTheory.PrimeCoordinates.InfiniteDepthScaling.pow_nine_le_card_dyadicPrimes hIndexJ hJPowLeTwoMulM).trans
      (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem interval_selection_of_prime_count : primeCountToIntervalSelection := by
  intro hW J hIndexJ B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hIndexJ
  have hJPos : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have hJPowPos : (0 : ℝ) < J ^ 10 := pow_pos hJPos 10
  refine ⟨?_, ?_⟩
  · have hn : (primeInterval J).card ≤ ((primeInterval J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((primeInterval J).card : ℝ) ≤ (((primeInterval J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [card_primeInterval_eq_primeCount] at hr
    have hWBound := hW J hIndexJ
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos hJPos 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, hASpec⟩ := primeInterval_mem_bounds hJPos.le hP
    refine ⟨hA, hASpec, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le hJPowPos hA
    have hLogTwoLeLogJ : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 hASpec
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) hJPowPos.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith

end ArithmeticCore.E.Setup2.isWindowWeight
