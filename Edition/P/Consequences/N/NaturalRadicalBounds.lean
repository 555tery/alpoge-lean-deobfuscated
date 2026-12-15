/- Reading edition
Combines prime-factor product estimates to establish submultiplicativity, invariance under
positive powers, an upper bound by the positive input and monotonicity under divisibility
for nonzero targets.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma natural_radical_pos2 (m : ℕ) : 0 < abcRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma natural_radical_mul_le4 (m n : ℕ) : abcRadical (m * n) ≤ abcRadical m * abcRadical n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [abcRadical] using Nat.one_le_iff_ne_zero.2 (natural_radical_pos2 n).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [abcRadical] using Nat.one_le_iff_ne_zero.2 (natural_radical_pos2 m).ne'
  classical
  rw [abcRadical, Nat.primeFactors_mul hm hn, abcRadical, abcRadical, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma natural_radical_le_self3 (m : ℕ) (hm : 0 < m) : abcRadical m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma natural_radical_le_of_dvd (m n : ℕ) (h : m ∣ n) (hn : n ≠ 0) : abcRadical m ≤ abcRadical n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem naturalRadical_properties : NaturalRadicalProperties :=
  ⟨natural_radical_mul_le4, fun m _ hk => by rw [abcRadical, Nat.primeFactors_pow m hk.ne', abcRadical], natural_radical_le_self3,
    natural_radical_le_of_dvd⟩

end ArithmeticResults
