/- Reading edition
Bounds the total l-adic valuation of norms of n − θ over an interval, times log l, by deg
K·N·log l/(l − 1) plus deg K·L, via prime-ideal multiplicities.
-/

module
public import P.AdditionalResults.S.SumOfValuationsOverIntervals
public import P.AdditionalResults.I.IntegerDivisibilityFromIdealPowers
public import P.AdditionalResults.P.PrimeIdealNormValuationDecomposition

@[expose] public section

open scoped NumberField

open Module

variable {K : Type*} [Field K] [NumberField K]

private lemma padicValNat_mul_log_le_log {l m : ℕ} (hl : l.Prime) (hm : m ≠ 0) :
    (padicValNat l m : ℝ) * Real.log l ≤ Real.log m := by
  have : Fact l.Prime := ⟨hl⟩
  have h : l ^ padicValNat l m ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) pow_padicValNat_dvd
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr hl.pos) _) (by exact_mod_cast h)

private lemma ideal_multiplicity_sum_bound (θ : 𝓞 K) {l : ℕ} (hl : l.Prime) (a : ℤ) (N : ℕ) {L : ℝ}
    (hLogEstimate : 0 ≤ L) (hNonzero : ∀ n ∈ Finset.Ioc a (a + N), Algebra.norm ℤ ((n : 𝓞 K) - θ) ≠ 0)
    (hL : ∀ n ∈ Finset.Ioc a (a + N), Real.log |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| ≤ L)
    {q : Ideal (𝓞 K)}
    (hq : q ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(l : 𝓞 K)})).toFinset) :
    (padicValNat l (Ideal.absNorm q) : ℝ) *
        (∑ n ∈ Finset.Ioc a (a + N), (multiplicity q (Ideal.span {(n : 𝓞 K) - θ}) : ℝ)) *
        Real.log l ≤
      ((multiplicity q (Ideal.span {(l : 𝓞 K)}) * padicValNat l (Ideal.absNorm q) : ℕ) : ℝ) *
        (N * Real.log l / ((l : ℝ) - 1) + L) := by
  classical
  have hLBound : Ideal.span {(l : 𝓞 K)} ≠ ⊥ := by simpa using hl.ne_zero
  have hqm := Multiset.mem_toFinset.mp hq
  obtain ⟨hqPrime3, hFloorLe⟩ := (Ideal.mem_normalizedFactors_iff hLBound).mp hqm
  have hqPos2 : q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hqm
  have : q.IsMaximal := hqPrime3.isMaximal hqPos2
  have hlq : (l : 𝓞 K) ∈ q := hFloorLe (Ideal.mem_span_singleton_self _)
  have hlog : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hl.one_lt.le)
  set e := multiplicity q (Ideal.span {(l : 𝓞 K)}) with he
  set f := padicValNat l (Ideal.absNorm q) with hf
  have he1 : 1 ≤ e := by
    rw [he, UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hqm) hLBound, normalize_eq]
    exact Multiset.count_pos.mpr hqm
  set v : ℤ → ℕ := fun n ↦ multiplicity q (Ideal.span {(n : 𝓞 K) - θ}) with hWitness
  set I := Finset.Ioc a (a + N) with hI
  have hsum : ∑ n ∈ I, (v n : ℝ) ≤ e * N / ((l : ℝ) - 1) + (I.sup v : ℕ) := by
    refine sum_valuation_le_of_dvd_sub hl.two_le he1 a N v (fun n hn ↦ Finset.le_sup hn) ?_
    intro j n m _ _ hjn hjm
    apply prime_pow_dvd_of_ideal_pow_dvd hl hlq
    rw [Ideal.dvd_span_singleton]
    have h1 := Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity hjn)
    have h2 := Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity hjm)
    convert (q ^ j).sub_mem h1 h2 using 1
    push_cast
    ring
  have hmax : (f : ℝ) * (I.sup v : ℕ) * Real.log l ≤ L := by
    rcases I.eq_empty_or_nonempty with h | h
    · simp [h, hLogEstimate]
    obtain ⟨n, hn, hNormV⟩ := Finset.exists_mem_eq_sup I h v
    have hx : (n : 𝓞 K) - θ ≠ 0 := fun h0 ↦ hNonzero n hn (by rw [h0]; simp)
    have hfv : f * v n ≤ padicValNat l (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs := by
      rw [padic_val_norm_eq_sum_multiplicity hx hl]
      exact Finset.single_le_sum
        (f := fun p ↦ padicValNat l (Ideal.absNorm p) * multiplicity p (Ideal.span {(n : 𝓞 K) - θ}))
        (fun _ _ ↦ Nat.zero_le _) hq
    have hNBound : (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hNonzero n hn)
    calc (f : ℝ) * (I.sup v : ℕ) * Real.log l = ((f * v n : ℕ) : ℝ) * Real.log l := by
          rw [hNormV]; push_cast; ring
      _ ≤ (padicValNat l (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) * Real.log l :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hfv) hlog
      _ ≤ Real.log ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) := padicValNat_mul_log_le_log hl hNBound
      _ = Real.log |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs]
      _ ≤ L := hL n hn
  have hef : (f : ℝ) * (I.sup v : ℕ) * Real.log l ≤ ((e * f : ℕ) : ℝ) * L := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · simp [h0]
    calc (f : ℝ) * (I.sup v : ℕ) * Real.log l ≤ 1 * L := by rw [one_mul]; exact hmax
      _ ≤ ((e * f : ℕ) : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_pos he1 hpos) hLogEstimate
  calc (f : ℝ) * (∑ n ∈ I, (v n : ℝ)) * Real.log l
      ≤ (f : ℝ) * (e * N / ((l : ℝ) - 1) + (I.sup v : ℕ)) * Real.log l := by
        gcongr
    _ = ((e * f : ℕ) : ℝ) * (N * Real.log l / ((l : ℝ) - 1)) +
          (f : ℝ) * (I.sup v : ℕ) * Real.log l := by
        push_cast; ring
    _ ≤ ((e * f : ℕ) : ℝ) * (N * Real.log l / ((l : ℝ) - 1)) + ((e * f : ℕ) : ℝ) * L := by
        gcongr
    _ = ((e * f : ℕ) : ℝ) * (N * Real.log l / ((l : ℝ) - 1) + L) := by ring

theorem sum_padicVal_norm_mul_log_le (θ : 𝓞 K) {l : ℕ} (hl : l.Prime) (a : ℤ) (N : ℕ) {L : ℝ}
    (hLogEstimate : 0 ≤ L) (hNonzero : ∀ n ∈ Finset.Ioc a (a + N), Algebra.norm ℤ ((n : 𝓞 K) - θ) ≠ 0)
    (hL : ∀ n ∈ Finset.Ioc a (a + N), Real.log |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| ≤ L) :
    (∑ n ∈ Finset.Ioc a (a + N), (padicValNat l (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ)) *
        Real.log l ≤ finrank ℚ K * N * Real.log l / ((l : ℝ) - 1) + finrank ℚ K * L := by
  classical
  set T := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(l : 𝓞 K)})).toFinset with hT
  have hsplit : ∀ n ∈ Finset.Ioc a (a + N),
      (padicValNat l (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) =
        ∑ q ∈ T, (padicValNat l (Ideal.absNorm q) : ℝ) *
          (multiplicity q (Ideal.span {(n : 𝓞 K) - θ}) : ℝ) := by
    intro n hn
    have hx : (n : 𝓞 K) - θ ≠ 0 := fun h0 ↦ hNonzero n hn (by rw [h0]; simp)
    rw [padic_val_norm_eq_sum_multiplicity hx hl]
    push_cast
    rfl
  calc (∑ n ∈ Finset.Ioc a (a + N),
        (padicValNat l (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ)) * Real.log l
      = ∑ q ∈ T, (padicValNat l (Ideal.absNorm q) : ℝ) *
          (∑ n ∈ Finset.Ioc a (a + N), (multiplicity q (Ideal.span {(n : 𝓞 K) - θ}) : ℝ)) *
          Real.log l := by
        rw [Finset.sum_congr rfl hsplit, Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ q ∈ T, ((multiplicity q (Ideal.span {(l : 𝓞 K)}) * padicValNat l (Ideal.absNorm q) : ℕ) :
          ℝ) * (N * Real.log l / ((l : ℝ) - 1) + L) :=
        Finset.sum_le_sum fun q hq ↦ ideal_multiplicity_sum_bound θ hl a N hLogEstimate hNonzero hL hq
    _ = finrank ℚ K * (N * Real.log l / ((l : ℝ) - 1) + L) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_multiplicity_val_eq_finrank hl]
    _ = finrank ℚ K * N * Real.log l / ((l : ℝ) - 1) + finrank ℚ K * L := by ring
