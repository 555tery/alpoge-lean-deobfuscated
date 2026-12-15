/- Reading edition
Proves factorization, nonvanishing, and divisibility lemmas for filtered prime-power
products and applies them to establish coprime and leading-divisor splitting properties.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2

theorem factorization_filtered_prime_prod (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (q : ℕ) :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l).factorization q =
      if P q then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun l hl =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne_zero),
    Finsupp.finset_sum_apply]
  have h : ∀ l ∈ n.primeFactors.filter P,
      (l ^ n.factorization l).factorization q = if l = q then n.factorization l else 0 := by
    intro l hl
    rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).factorization_pow,
      Finsupp.single_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases hq : q ∈ n.primeFactors
  · simp [Finset.mem_filter, hq]
  · have h0 : n.factorization q = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
    simp [Finset.mem_filter, hq, h0]

theorem filtered_prime_prod_ne_zero (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l hl =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne_zero

theorem filtered_prime_prod_dvd (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  refine (Nat.factorization_le_iff_dvd (filtered_prime_prod_ne_zero n P) hn).1
    (Finsupp.le_def.2 fun q => ?_)
  rw [factorization_filtered_prime_prod]
  split_ifs <;> simp

theorem factor_splitting_properties : factorSplittingProperties := by
  intro a₀ y m ha hy hm hk
  have hA : a₀.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hy
  have hM : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have hk' : ∀ l k : ℕ, l.Prime → l ^ k ∣ y.natAbs → l ^ k ∣ m.natAbs → l ^ k ∣ a₀.natAbs := by
    intro l k hl h1 h2
    have h := hk l k hl (by exact_mod_cast Int.ofNat_dvd_left.2 h1)
      (by exact_mod_cast Int.ofNat_dvd_left.2 h2)
    exact Int.ofNat_dvd_left.1 (by exact_mod_cast h)
  have hDivDvdY : leadingDivisorOfY a₀ y m ∣ y.natAbs := filtered_prime_prod_dvd _ _
  have hDivNe : leadingDivisorOfY a₀ y m ≠ 0 := filtered_prime_prod_ne_zero _ _
  have hDivFactorization : ∀ q, (leadingDivisorOfY a₀ y m).factorization q =
      if q ∣ m.natAbs ∧ y.natAbs.factorization q ≤ a₀.natAbs.factorization q
      then y.natAbs.factorization q else 0 := fun q => factorization_filtered_prime_prod _ _ q
  have h1 : leadingCofactorOfY a₀ y m * leadingDivisorOfY a₀ y m = y.natAbs := Nat.div_mul_cancel hDivDvdY
  have hVarNe : leadingCofactorOfY a₀ y m ≠ 0 := fun h => hY (by rw [← h1, h, zero_mul])
  have hVarFactorization : ∀ q, (leadingCofactorOfY a₀ y m).factorization q =
      if q ∣ m.natAbs ∧ y.natAbs.factorization q ≤ a₀.natAbs.factorization q
      then 0 else y.natAbs.factorization q := by
    intro q
    show (y.natAbs / leadingDivisorOfY a₀ y m).factorization q = _
    rw [Nat.factorization_div hDivDvdY, Finsupp.tsub_apply, hDivFactorization]
    split_ifs <;> simp
  have h2 : leadingDivisorOfY a₀ y m ∣ a₀.natAbs := by
    refine (Nat.factorization_le_iff_dvd hDivNe hA).1 (Finsupp.le_def.2 fun q => ?_)
    rw [hDivFactorization]
    split_ifs with h
    · exact h.2
    · exact Nat.zero_le _
  have h3 : coprimePartOfValue a₀ y m ∣ m.natAbs := filtered_prime_prod_dvd _ _
  have hS0 : coprimePartOfValue a₀ y m ≠ 0 := filtered_prime_prod_ne_zero _ _
  have hCofactorFact : ∀ q, (coprimePartOfValue a₀ y m).factorization q =
      if ¬ q ∣ leadingCofactorOfY a₀ y m then m.natAbs.factorization q else 0 :=
    fun q => factorization_filtered_prime_prod _ _ q
  have h4 : m.natAbs / coprimePartOfValue a₀ y m ∣ a₀.natAbs := by
    have hD0 : m.natAbs / coprimePartOfValue a₀ y m ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h3) (Nat.pos_of_ne_zero hS0)).ne'
    refine (Nat.factorization_le_iff_dvd hD0 hA).1 (Finsupp.le_def.2 fun q => ?_)
    rw [Nat.factorization_div h3, Finsupp.tsub_apply, hCofactorFact]
    by_cases hq : q ∣ leadingCofactorOfY a₀ y m
    · rw [if_neg (not_not.2 hq), Nat.sub_zero]
      by_cases hp : q.Prime
      · have hSizeEstimate := (hp.dvd_iff_one_le_factorization hVarNe).1 hq
        rw [hVarFactorization] at hSizeEstimate
        split_ifs at hSizeEstimate with hP
        · omega
        · by_cases hMBound3 : q ∣ m.natAbs
          · have hlt : ¬ y.natAbs.factorization q ≤ a₀.natAbs.factorization q :=
              fun h => hP ⟨hMBound3, h⟩
            have hd := hk' q (min (y.natAbs.factorization q) (m.natAbs.factorization q)) hp
              ((hp.pow_dvd_iff_le_factorization hY).2 (min_le_left _ _))
              ((hp.pow_dvd_iff_le_factorization hM).2 (min_le_right _ _))
            have hle := (hp.pow_dvd_iff_le_factorization hA).1 hd
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hMBound3]
            exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    · rw [if_pos hq]
      simp
  have h5 : Nat.Coprime (coprimePartOfValue a₀ y m) (leadingCofactorOfY a₀ y m) := by
    refine Nat.coprime_of_dvd fun q hq hqDvdLeft hSizeEstimate => ?_
    have h := (hq.dvd_iff_one_le_factorization hS0).1 hqDvdLeft
    rw [hCofactorFact] at h
    rw [if_neg (not_not.2 hSizeEstimate)] at h
    omega
  exact ⟨h1, h2, h3, h4, h5⟩

end ArithmeticCore.Roth2
