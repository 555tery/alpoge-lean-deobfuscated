/- Reading edition
Groups prime factors by multiplicity into pairwise coprime divisors with bounded exponents
and estimates their weighted logarithmic sums using the integer and its radical.
-/

module

public import P.Auxiliary.S.SignTensorApproximationHardness

@[expose] public section

open UniqueFactorizationMonoid

namespace AuxiliaryTheory.CoordinateModels.PrimeFactorGroups
variable {r m : ℕ}

def weightLevelSet (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
def exists_root_of_pow_eq (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
def coordinateSubmodule (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with weightLevelSet r (m.factorization l) = j, l ^ exists_root_of_pow_eq r (m.factorization l)

theorem ex_bounds (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex
  split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), Nat.le_of_lt_succ j.2⟩

private theorem ex_and_multiplier_of_small {v : ℕ} (hWitness : 0 < v) (h : v ≤ r ^ 2) : ex r (weightLevelSet r v) = v ∧
    exists_root_of_pow_eq r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hWitness.ne' (congrArg Fin.val e)
  simp only [ex, weightLevelSet, exists_root_of_pow_eq, h, ↓reduceDIte, ↓reduceIte, this, and_self]

private theorem ex_and_multiplier_of_large {v : ℕ} (h : r ^ 2 < v) : ex r (weightLevelSet r v) = r ∧
    exists_root_of_pow_eq r v = v / r := by
  simp only [ex, weightLevelSet, exists_root_of_pow_eq, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

private theorem ex_mul_multiplier_le {v : ℕ} (hWitness : 0 < v) : ex r (weightLevelSet r v) * exists_root_of_pow_eq r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_and_multiplier_of_small hWitness h).2, (ex_and_multiplier_of_small hWitness h).1, mul_one]
  · rw [(ex_and_multiplier_of_large h).2, (ex_and_multiplier_of_large h).1]
    exact Nat.mul_div_le v r

private theorem excess_multiplicity_lower_bound (hr : 1 ≤ r) {v : ℕ} (hWitness : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (weightLevelSet r v) : ℝ) - 1) * exists_root_of_pow_eq r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_and_multiplier_of_small hWitness h).2, (ex_and_multiplier_of_small hWitness h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(ex_and_multiplier_of_large h).2, (ex_and_multiplier_of_large h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

theorem factor_group_pos (j : Fin (r ^ 2 + 1)) : 0 < coordinateSubmodule r m j :=
  Finset.prod_pos fun _ hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _

private theorem factorization_pos_of_mem_primes {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)

theorem factor_group_pow_dvd (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : coordinateSubmodule r m j ^ ex r j ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [coordinateSubmodule, ← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.factorization l) fun l hl => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨hl', e⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul, mul_comm, ← e]
  exact pow_dvd_pow _ (ex_mul_multiplier_le (factorization_pos_of_mem_primes hl'))

theorem factor_group_dvd (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : coordinateSubmodule r m j ∣ m :=
  (dvd_pow_self _ (Nat.ne_of_gt (ex_bounds hr j).1)).trans (factor_group_pow_dvd hm j)

theorem factor_groups_coprime {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') : Nat.Coprime (coordinateSubmodule r m j)
    (coordinateSubmodule r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl') ?_
  rintro rfl
  exact h (e.symm.trans e')

private theorem sum_log_groups_eq_sum_primes (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (coordinateSubmodule r m j) * g j =
    ∑ l ∈ m.primeFactors, g (weightLevelSet r (m.factorization l)) * exists_root_of_pow_eq r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => weightLevelSet r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordinateSubmodule, Nat.cast_prod, Real.log_prod fun l hl => ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Nat.cast_pow, Real.log_pow]
    ring
  · exact Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _).ne'

private theorem log_eq_sum_prime_multiplicities (m : ℕ) : Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m

private theorem log_radical_eq_sum_log_primes (m : ℕ) : Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hl).ne']

theorem sum_log_groups_mul_ex_le : ∑ j, Real.log (coordinateSubmodule r m j) * ex r j ≤ Real.log m := by
  rw [sum_log_groups_eq_sum_primes, log_eq_sum_prime_multiplicities]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg l)
  exact_mod_cast ex_mul_multiplier_le (factorization_pos_of_mem_primes hl)

theorem log_radical_gap_le_weighted_sum (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (coordinateSubmodule r m j) * ((ex r j : ℝ) - 1) := by
  rw [sum_log_groups_eq_sum_primes, log_radical_eq_sum_log_primes, log_eq_sum_prime_multiplicities, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_right (excess_multiplicity_lower_bound hr (factorization_pos_of_mem_primes hl)) (Real.log_natCast_nonneg l)
  linarith

theorem log_radical_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.2 (Nat.radical_pos m)).ne' (Nat.cast_pos.2 (Nat.radical_pos n)).ne']

end AuxiliaryTheory.CoordinateModels.PrimeFactorGroups
