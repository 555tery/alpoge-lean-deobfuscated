/- Reading edition
Combines an interval radical estimate at index 2j + 1 with two auxiliary bounds to obtain
a product estimate of order n^(2+1/(j+1)).
-/

module
public import P.Arithmetic.P.PolynomialRadicalAndPrimePartEstimates
public import P.Arithmetic.P.PowerfulPartProductFromRadicalGrowth

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances
    ArithmeticCore.ExplicitTowerInstances.RadicalToPowerfulPartProductBound

namespace IntervalProductFromRadicalBound

theorem sub_inv_double_succ_eq_sub_half_inv (k j : ℕ) :
    (k : ℝ) - 1 - 1 / (((2 * j + 1 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 - 1 / ((j : ℝ) + 1) / 2 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

theorem natural_radical_pos5 (m : ℕ) : 0 < abcRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

end IntervalProductFromRadicalBound

open IntervalProductFromRadicalBound in
theorem interval_product_of_radical_bound : IntervalProductFromRadicalBound := by
  intro hB hR c hc k hk j n hn
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  have hnNonneg : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  set C : ℝ := (c k (2 * j + 1) : ℝ) with hC
  have hMemRadical : x ≤ C * (abcRadical P : ℝ) := by
    have := hc k hk (2 * j + 1) n hn
    rwa [sub_inv_double_succ_eq_sub_half_inv] at this
  have hRBound : (0 : ℝ) < abcRadical P := by exact_mod_cast natural_radical_pos5 P
  have hMainBound : ((∏ m ∈ Finset.Ioc n (n + k), squarefullPart m : ℕ) : ℝ) * (abcRadical P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast powerful_prod_mul_radical_sq_le hB hR n k
  have hPBound3 : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast consecutive_prod_le_scaled_pow n k hn
  have hx0 : 0 ≤ x := by positivity
  have hP2 : (P : ℝ) ^ 2 ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hPBound3 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
        rw [← radical_pow_sq_mul_growth_eq (n : ℝ) hnNonneg k ε, ← hx]
        ring
  have hcx : x ^ 2 ≤ (C * (abcRadical P : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 hMemRadical 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), squarefullPart m : ℕ) : ℝ) * (abcRadical P : ℝ) ^ 2 ≤
      ((intervalProductConstant c k j : ℕ) : ℝ) * (n : ℝ) ^ (2 + ε) * (abcRadical P : ℝ) ^ 2 := by
    refine hMainBound.trans (hP2.trans ?_)
    have : ((intervalProductConstant c k j : ℕ) : ℝ) = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) := by
      simp [intervalProductConstant, hC]
    rw [this]
    calc (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2
        ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (C * (abcRadical P : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcx (by positivity)
      _ = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (abcRadical P : ℝ) ^ 2 := by ring
  have := le_of_mul_le_mul_right hfin (pow_pos hRBound 2)
  simpa using this

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
