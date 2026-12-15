/- Reading edition
Combines a radical estimate with the primorial bound 4ᴾ and logarithmic inequalities to
obtain an explicit bound involving the prime factors.
-/

module
public import P.Consequences.S.SparseDigitRadicalAndPowerBounds

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem radical_le_four_pow_of_prime_bound {N P : ℕ} (hP : ∀ p ∈ N.primeFactors, p ≤ P) :
    abcRadical N ≤ 4 ^ P := by
  refine le_trans ?_ (primorial_le_four_pow P)
  refine Nat.le_of_dvd (primorial_pos P) ?_
  unfold abcRadical primorial
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  exact Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hP p hp)), Nat.prime_of_mem_primeFactors hp⟩

private theorem one_le_natural_radical (N : ℕ) : 1 ≤ abcRadical N :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem log_le_nat_log_two_add_one2 {C : ℕ} (hC : 1 ≤ C) :
    Real.log C ≤ (Nat.log 2 C + 1 : ℕ) := by
  have hlt : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
  have hConstPos2 : (0 : ℝ) < C := by exact_mod_cast hC
  have hle : (C : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 C + 1) := by exact_mod_cast hlt.le
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLog2Nonneg : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  calc Real.log C ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 C + 1)) := Real.log_le_log hConstPos2 hle
    _ = (Nat.log 2 C + 1 : ℕ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (Nat.log 2 C + 1 : ℕ) * 1 :=
        mul_le_mul_of_nonneg_left hLogTwoLeOne (by positivity)
    _ = (Nat.log 2 C + 1 : ℕ) := mul_one _

private theorem log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  rw [h4]
  linarith

theorem prime_factor_bound_of_radical_bound : SparseDigitPrimeOfRadical := by
  intro κ C hR g hg k N hN hcop hEAux5
  set κ' := max (κ g k) 1
  set C' := max (C g k) 1
  have hκ' : 1 ≤ κ' := le_max_right _ _
  have hC' : 1 ≤ C' := le_max_right _ _
  have hNonzero : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  set P := N.primeFactors.max' hNonzero
  have hPMem : P ∈ N.primeFactors := Finset.max'_mem _ _
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hPMem
  refine ⟨P, hPp, Nat.dvd_of_mem_primeFactors hPMem, ?_⟩
  have hMemRadical : (abcRadical N : ℝ) ≤ (4 : ℝ) ^ P := by
    exact_mod_cast radical_le_four_pow_of_prime_bound fun p hp => Finset.le_max' _ p hp
  have hOneLeRad : (1 : ℝ) ≤ abcRadical N := by exact_mod_cast one_le_natural_radical N
  have hbound : (N : ℝ) ≤ C' * (4 : ℝ) ^ (P * κ') := by
    calc (N : ℝ) ≤ C g k * (abcRadical N : ℝ) ^ (κ g k) := hR g hg k N (by omega) hcop hEAux5
      _ ≤ C' * (abcRadical N : ℝ) ^ (κ g k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity)
      _ ≤ C' * (abcRadical N : ℝ) ^ κ' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeRad (le_max_left _ _))
            (by positivity)
      _ ≤ C' * ((4 : ℝ) ^ P) ^ κ' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hMemRadical _) (by positivity)
      _ = C' * (4 : ℝ) ^ (P * κ') := by rw [pow_mul]
  have hNPosR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hCPrimePos : (0 : ℝ) < C' := by exact_mod_cast hC'
  have hLogNormBound : Real.log N ≤ Real.log C' + (P * κ' : ℕ) * Real.log 4 := by
    have := Real.log_le_log hNPosR hbound
    rwa [Real.log_mul hCPrimePos.ne' (by positivity), Real.log_pow] at this
  have hLogNe := log_le_nat_log_two_add_one2 hC'
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hPp.one_lt.le
  have h4 : (P * κ' : ℕ) * Real.log 4 ≤ (P * κ' : ℕ) * 2 :=
    mul_le_mul_of_nonneg_left log_four_le_two (by positivity)
  have hLP : ((Nat.log 2 C' + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 C' + 1 : ℕ) : ℝ) * P := by
    nlinarith
  change Real.log N ≤ ((Nat.log 2 C' + 1 + 2 * κ' : ℕ) : ℝ) * P
  push_cast at hLogNormBound hLogNe h4 hLP ⊢
  nlinarith

end ArithmeticResults
