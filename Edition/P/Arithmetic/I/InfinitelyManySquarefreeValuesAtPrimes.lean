/- Reading edition
Combines positive sieve density, Mangoldt series estimates and large prime-square bounds
to deduce infinitely many squarefree values at primes from a bad-count estimate.
-/

module
public import P.Arithmetic.S.SquarefreePrimeSieveHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial Filter

private lemma exists_large_log_div_le (z₀ : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ z : ℕ, z₀ ≤ z ∧ 2 * K * Real.log z / z ≤ c := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul (2 * K)
  rw [mul_zero] at h'
  obtain ⟨z, hz, hz₀⟩ := ((h'.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop z₀)).exists
  refine ⟨z, hz₀, le_of_eq_of_le ?_ hz.le⟩
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  ring

private lemma prime_sq_dvd_sieveModulus {l z : ℕ} (hl : l.Prime) (hLogNonneg2 : l ≤ z) : l ^ 2 ∣ sieveModulus z := by
  unfold sieveModulus primorial
  exact pow_dvd_pow_of_dvd
    (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hLogNonneg2), hl⟩)) 2

private lemma large_prime_sq_dvd_of_good_residue {f : ℤ[X]} {z n : ℕ} (hS : n % sieveModulus z ∈ admissibleResidues f z)
    (hsq : ¬ Squarefree (f.eval (n : ℤ))) :
    ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨l, hl, hdvd⟩ := hsq
  have hDvdFact : (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) := by
    rw [sq, ← Int.natCast_mul]
    exact Int.natCast_dvd.2 hdvd
  refine ⟨l, hl, ?_, hDvdFact⟩
  by_contra hLogNonneg2
  push Not at hLogNonneg2
  apply (Finset.mem_filter.1 hS).2.2 l (Finset.mem_range.2 (Nat.lt_succ_of_le hLogNonneg2)) hl
  have hQ : (l : ℤ) ^ 2 ∣ ((sieveModulus z : ℕ) : ℤ) := by exact_mod_cast prime_sq_dvd_sieveModulus hl hLogNonneg2
  have hdiff : ((sieveModulus z : ℕ) : ℤ) ∣ (n : ℤ) - ((n % sieveModulus z : ℕ) : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod n (sieveModulus z))
    push_cast at h
    exact ⟨((n / sieveModulus z : ℕ) : ℤ), by push_cast; linarith⟩
  have h2 := (hQ.trans hdiff).trans (sub_dvd_eval_sub _ _ f)
  simpa using dvd_sub hDvdFact h2

private lemma div_nat_rpow_le_self {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) {n : ℕ} (h0 : n = 0 → b = 0) :
    b / (n : ℝ) ^ x ≤ b := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [h0 hn]
  · exact div_le_self hb (Real.one_le_rpow (by exact_mod_cast hn) hx)

private lemma tsum_le_three_tsums {t A B D : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (h : ∀ n, t n ≤ A n + B n + D n)
    (hA : Summable A) (hB : Summable B) (hD : Summable D) :
    ∑' n, t n ≤ ∑' n, A n + ∑' n, B n + ∑' n, D n := by
  have hs := (hA.add hB).add hD
  have hle := Summable.tsum_le_tsum h (hs.of_nonneg_of_le ht h) hs
  rwa [Summable.tsum_add (hA.add hB) hD, Summable.tsum_add hA hB] at hle

open scoped Classical in
theorem infinite_squarefree_primes_of_bad_count (hB : LargePrimeSquareLogSumBound) (hP : DirichletBoundOfPartialSums)
    (hA : PositiveGoodResidueDensity)
    (hL : MangoldtResidueSeriesLowerBound) (hT : NonprimeMangoldtSeriesBound) : InfiniteSquarefreePrimesOfBadCount := by
  intro f η hsep hdeg hloc hη hEightEq hBadCard
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hfNeZero2 : f ≠ 0 := fun h => by simp [h] at hdeg
  obtain ⟨c₀, hc₀, hAtOne⟩ := hA f hsep hdeg hloc
  obtain ⟨z₀, K, hK⟩ := hB f η hsep hdeg hη hEightEq hBadCard
  obtain ⟨z, hzMemSet, hz⟩ := exists_large_log_div_le z₀ (max K 0) (half_pos hc₀)
  obtain ⟨ConsistentWithZero, hzAux4⟩ := hK z hzMemSet
  have hQ : 1 ≤ sieveModulus z := pow_pos (primorial_pos z) 2
  have hProductBound31 : ∀ a ∈ admissibleResidues f z, a < sieveModulus z ∧ a.Coprime (sieveModulus z) := fun a ha =>
    ⟨Finset.mem_range.1 (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.1⟩
  obtain ⟨C₁, hC₁⟩ := hL (sieveModulus z) (admissibleResidues f z) hQ hProductBound31
  have hErrorBound2 : c₀ ≤ ((admissibleResidues f z).card : ℝ) / (sieveModulus z).totient :=
    (le_div_iff₀ (by exact_mod_cast Nat.totient_pos.2 hQ)).2 (hAtOne z)
  have hroots : {n : ℕ | f.eval (n : ℤ) = 0}.Finite :=
    ((Polynomial.finite_setOfPred_isRoot hfNeZero2).preimage Nat.cast_injective.injOn).subset fun n hn => hn
  obtain ⟨N, hN⟩ := (hfin.union hroots).bddAbove
  have hα : 0 ≤ max K 0 * Real.log z / z :=
    div_nonneg (mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg z)) (Nat.cast_nonneg z)
  obtain ⟨CP, hCP⟩ := hP
    (fun n => if n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ)
      then Real.log n else 0) (max K 0 * Real.log z / z) ConsistentWithZero (η / 2)
    (fun n => by split_ifs <;> simp [Real.log_natCast_nonneg]) hα (by linarith) (by linarith) (fun X => by
      have h := hzAux4 X
      rw [Finset.sum_filter] at h
      refine h.trans ?_
      have hnn : 0 ≤ (X : ℝ) * Real.log z / z :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg z)) (Nat.cast_nonneg _)
      have hKX : K * X * Real.log z / z ≤ max K 0 * Real.log z / z * X :=
        calc K * X * Real.log z / z = K * (X * Real.log z / z) := by ring
          _ ≤ max K 0 * (X * Real.log z / z) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
          _ = max K 0 * Real.log z / z * X := by ring
      linarith)
  obtain ⟨MinimalLieDomainGaloisTransport, hCAux3⟩ := hT
  set M : ℝ := max (C₁ + MinimalLieDomainGaloisTransport + ∑ n ∈ Finset.range (N + 1),
      ArithmeticFunction.vonMangoldt n + CP) 0 + 1 with hM
  have hMPos : 0 < M := by positivity
  set δ : ℝ := min 1 (c₀ / (4 * M))
  have hDeltaPos2 : 0 < δ := lt_min one_pos (by positivity)
  have hx1 : (1 : ℝ) < 1 + δ := by linarith
  have hx2 : 1 + δ ≤ 2 := by linarith [min_le_left 1 (c₀ / (4 * M))]
  have hx0 : (0 : ℝ) ≤ 1 + δ := by linarith
  have hsub : 1 + δ - 1 = δ := by ring
  obtain ⟨hDSum, hDBound2⟩ := hCP (1 + δ) hx1 hx2
  obtain ⟨hSumEstimate2, hUpper3⟩ := hCAux3 (1 + δ) hx1
  have hLow4 := hC₁ (1 + δ) hx1 hx2
  rw [hsub] at hLow4 hDBound2
  have hBSum : Summable fun n : ℕ =>
      (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) :=
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by
      rw [ite_eq_right (fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))), zero_div]
  have hBUpper : ∑' n : ℕ, (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) ≤
      ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => by
      rw [ite_eq_right (fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))), zero_div]]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]
    exact div_nat_rpow_le_self hx0 ArithmeticFunction.vonMangoldt_nonneg fun h => by simp [h]
  have hInd2 := tsum_le_three_tsums
    (t := fun n : ℕ => (if n % sieveModulus z ∈ admissibleResidues f z then ArithmeticFunction.vonMangoldt n else 0) /
      (n : ℝ) ^ (1 + δ))
    (fun n => div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg])
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n => by
      have hpos : 0 ≤ (n : ℝ) ^ (1 + δ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have h1 : 0 ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]) hpos
      have h2 : 0 ≤ (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]) hpos
      have h3 : 0 ≤ (if n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ)
          then Real.log n else 0) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [Real.log_natCast_nonneg]) hpos
      by_cases hnS : n % sieveModulus z ∈ admissibleResidues f z
      swap
      · rw [ite_eq_right hnS, zero_div]
        linarith
      rw [ite_eq_left hnS]
      by_cases hp : n.Prime
      swap
      · rw [ite_eq_right hp]
        linarith
      by_cases hnN : n ≤ N
      · rw [ite_eq_left hnN]
        linarith
      have hsq : ¬ Squarefree (f.eval (n : ℤ)) := fun h => hnN (hN (Or.inl ⟨hp, h⟩))
      have h0 : f.eval (n : ℤ) ≠ 0 := fun h => hnN (hN (Or.inr h))
      have hCompare : n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) :=
        ⟨hp, h0, large_prime_sq_dvd_of_good_residue hnS hsq⟩
      rw [ite_eq_left hCompare]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at h1 h2 ⊢
      linarith)
    hSumEstimate2 hBSum hDSum
  have hRewriteAux : 2 * (max K 0 * Real.log z / z) = 2 * max K 0 * Real.log z / z := by ring
  have hα2 : 2 * (max K 0 * Real.log z / z) / δ ≤ c₀ / 2 / δ :=
    div_le_div_of_nonneg_right (by linarith) hDeltaPos2.le
  have hDensity3 : c₀ / δ ≤ ((admissibleResidues f z).card : ℝ) / (sieveModulus z).totient / δ :=
    div_le_div_of_nonneg_right hErrorBound2 hDeltaPos2.le
  have hPowLe : 2 * M ≤ c₀ / 2 / δ := by
    have h := div_le_div_of_nonneg_left (by linarith : 0 ≤ c₀ / 2) hDeltaPos2 (min_le_right 1 (c₀ / (4 * M)))
    have he : c₀ / 2 / (c₀ / (4 * M)) = 2 * M := by field_simp; ring
    linarith
  have hsplit : c₀ / δ = c₀ / 2 / δ + c₀ / 2 / δ := by ring
  have hSizeBound : C₁ + MinimalLieDomainGaloisTransport + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP < M := by
    rw [hM]; linarith [le_max_left (C₁ + MinimalLieDomainGaloisTransport + ∑ n ∈ Finset.range (N + 1),
        ArithmeticFunction.vonMangoldt n + CP) 0]
  linarith

end ArithmeticCore.PolynomialValues2
