/- Reading edition
Establishes logarithm decompositions of integer prime-power factorizations and uses them
to bound the logarithm of the coprime part via grouped prime-power factors.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2

theorem one_le_factorization_of_prime_factor {M l : ℕ} (hl : l ∈ M.primeFactors) :
    1 ≤ M.factorization l :=
  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))

theorem mem_prime_factors_prod_prime_pow {S : Finset ℕ} {g : ℕ → ℕ} (hS : ∀ q ∈ S, q.Prime)
    (hg : ∀ q ∈ S, g q ≠ 0) (l : ℕ) : l ∈ (∏ q ∈ S, q ^ g q).primeFactors ↔ l ∈ S := by
  have hNonzero : ∏ q ∈ S, q ^ g q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  rw [Nat.mem_primeFactors_of_ne_zero hNonzero]
  constructor
  · rintro ⟨hl, hdvd⟩
    obtain ⟨q, hq, hlq⟩ := (Prime.dvd_finsetProd_iff hl.prime (fun q => q ^ g q)).mp hdvd
    have hLogEstimate3 : l = q := (Nat.prime_dvd_prime_iff_eq hl (hS q hq)).mp (hl.dvd_of_dvd_pow hlq)
    exact hLogEstimate3 ▸ hq
  · intro hl
    exact ⟨hS l hl, dvd_trans (dvd_pow_self l (hg l hl)) (Finset.dvd_prod_of_mem (fun q => q ^ g q) hl)⟩

theorem log_prod_pow_nat {s : Finset ℕ} (hs : ∀ l ∈ s, l ≠ 0) (g : ℕ → ℕ) :
    Real.log ((∏ l ∈ s, l ^ g l : ℕ) : ℝ) = ∑ l ∈ s, (g l : ℝ) * Real.log l := by
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro l hl
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (hs l hl))

theorem log_abs_int_eq_sum_factorization (m : ℤ) :
    Real.log |(m : ℝ)| = ∑ l ∈ m.natAbs.primeFactors, (m.natAbs.factorization l : ℝ) * Real.log l := by
  have habs : |(m : ℝ)| = ((m.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

theorem prime_power_group_log_bound : primePowerGroupLogBound := by
  intro hEnergy n r a₀ y m hr hnr hn _hm
  have hSuppSub : m.natAbs.primeFactors.filter (fun l => ¬ l ∣ leadingCofactorOfY a₀ y m) ⊆ m.natAbs.primeFactors :=
    Finset.filter_subset _ _
  have hlog : ∀ l ∈ m.natAbs.primeFactors, 0 ≤ Real.log l := fun l hl =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le)
  have hT : (coprimePartOfValue a₀ y m).primeFactors = m.natAbs.primeFactors.filter (fun l => ¬ l ∣ leadingCofactorOfY a₀ y m) := by
    ext l
    unfold coprimePartOfValue
    exact mem_prime_factors_prod_prime_pow (fun q hq => Nat.prime_of_mem_primeFactors (hSuppSub hq))
      (fun q hq => Nat.one_le_iff_ne_zero.mp (one_le_factorization_of_prime_factor (hSuppSub hq))) l
  have parallelLineFiber : Real.log (coprimePartOfValue a₀ y m) = ∑ l ∈ m.natAbs.primeFactors.filter (fun l =>
      ¬ l ∣ leadingCofactorOfY a₀ y m),
      (m.natAbs.factorization l : ℝ) * Real.log l := by
    unfold coprimePartOfValue
    exact log_prod_pow_nat (fun q hq => (Nat.prime_of_mem_primeFactors (hSuppSub hq)).ne_zero) _
  have hU : ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (primePowerGroup r e a₀ y m) =
      ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ leadingCofactorOfY a₀ y m),
        ((groupedExponent r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
          ((groupedExponent2 r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
    have h1 : ∀ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (primePowerGroup r e a₀ y m) =
        ∑ l ∈ (m.natAbs.primeFactors.filter (fun l => ¬ l ∣ leadingCofactorOfY a₀ y m)).filter
            (fun l => groupedExponent r (m.natAbs.factorization l) = e),
          ((groupedExponent r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((groupedExponent2 r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
      intro e _
      unfold primePowerGroup
      rw [hT, log_prod_pow_nat (fun q hq => (Nat.prime_of_mem_primeFactors
        (hSuppSub (Finset.filter_subset _ _ hq))).ne_zero) (fun l => groupedExponent2 r (m.natAbs.factorization l)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [(Finset.mem_filter.mp hl).2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hEnergy n r _ hn hr hnr (one_le_factorization_of_prime_factor (hSuppSub hl))).1)) _
  have key : ∀ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ leadingCofactorOfY a₀ y m),
      (m.natAbs.factorization l : ℝ) * Real.log l -
          ((groupedExponent r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((groupedExponent2 r (m.natAbs.factorization l) : ℝ) * Real.log l) ≤
        ((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
          n / r * ((m.natAbs.factorization l : ℝ) * Real.log l) := by
    intro l hl
    have h3 := (hEnergy n r _ hn hr hnr (one_le_factorization_of_prime_factor (hSuppSub hl))).2.2
    rw [Nat.cast_mul, min_comm] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (hlog l (hSuppSub hl))
    calc _ = ((m.natAbs.factorization l : ℝ) - (groupedExponent2 r (m.natAbs.factorization l) : ℝ) *
          ((groupedExponent r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ)) * Real.log l := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  have h1 := Finset.sum_le_sum key
  have e1 : ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ leadingCofactorOfY a₀ y m),
      ((m.natAbs.factorization l : ℝ) * Real.log l -
          ((groupedExponent r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((groupedExponent2 r (m.natAbs.factorization l) : ℝ) * Real.log l)) =
      ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ leadingCofactorOfY a₀ y m),
          (m.natAbs.factorization l : ℝ) * Real.log l -
        ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ leadingCofactorOfY a₀ y m),
          ((groupedExponent r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((groupedExponent2 r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
    rw [Finset.sum_sub_distrib]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hSuppSub (f := fun l =>
      ((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
        n / r * ((m.natAbs.factorization l : ℝ) * Real.log l))
    (fun l hl _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlog l hl))
      (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hlog l hl))))
  have e3 : ∑ l ∈ m.natAbs.primeFactors, (((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
        n / r * ((m.natAbs.factorization l : ℝ) * Real.log l)) =
      truncatedLogCounting (n - 1) m + n / r * Real.log |(m : ℝ)| := by
    unfold truncatedLogCounting
    rw [Finset.sum_add_distrib, log_abs_int_eq_sum_factorization, Finset.mul_sum]
  linarith [h1, e1, h2, e3, parallelLineFiber, hU]

end ArithmeticCore.Roth2
