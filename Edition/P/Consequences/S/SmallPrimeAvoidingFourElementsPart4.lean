/- Reading edition
Under a prime estimate and a height bound, either bounds p or finds a different small
prime of degree one where four elements have vanishing order zero.
-/

module
public import P.Consequences.H.HeightBoundForRationalPrimeSupportPart2
public import P.Consequences.H.HermiteRadiusAuxiliaryBoundPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma sum_union_le_of_nonneg2 (A B : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  have := Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)
  linarith

private lemma distinct_primes_not_in_proper_ideal {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊤)
    {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (hNonzero : l ≠ l') (h : (l : 𝓞 K) ∈ I)
    (h' : (l' : 𝓞 K) ∈ I) : False := by
  have hc : IsCoprime (l : ℤ) (l' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hl').2 hNonzero)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 K))
  apply hI
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma log_bad_prime_cost_le (d : ℝ) (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have hLogTwo3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have hHalfBound : 3 * Real.log 2 ≤ 3 * d * Real.log 2 := by nlinarith
  nlinarith

theorem le_bound_or_exists_prime_of_zero_orders (hG3 : SmallSplitPrimeOutsideSet) {K : Type} [Field K]
    [NumberField K] (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0)
    (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧
      (l : ℝ) ≤ heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, projectiveVanishingOrder q (x k) = 0 := by
  classical
  choose S hSp hSApply hSumAux4 using fun k => exists_prime_support_log_sum_le (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have hTPow5 : ∀ l ∈ T, l.Prime := by
    intro l hl
    rw [hT, Finset.mem_union] at hl
    rcases hl with hl | hl
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.1 hl]; exact Nat.prime_three
    · simp only [Finset.mem_union] at hl
      rcases hl with ((hl | hl) | hl) | hl
      · exact hSp 0 l hl
      · exact hSp 1 l hl
      · exact hSp 2 l hl
      · exact hSp 3 l hl
  have hBasicBound : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hlog : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have hLogSumBound9 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K * (h + 9) := by
    have hPP23Eq : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sum_union_le_of_nonneg2 {2, 3} (S 0 ∪ S 1 ∪ S 2 ∪ S 3) hlog
    have hu1 := sum_union_le_of_nonneg2 (S 0 ∪ S 1 ∪ S 2) (S 3) hlog
    have hu2 := sum_union_le_of_nonneg2 (S 0 ∪ S 1) (S 2) hlog
    have hu3 := sum_union_le_of_nonneg2 (S 0) (S 1) hlog
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := log_bad_prime_cost_le (finrank ℚ K) hBasicBound
    have h0 := hSumAux4 0
    have h1 := hSumAux4 1
    have h2 := hSumAux4 2
    have h3 := hSumAux4 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K * (h + 9) := by nlinarith
  obtain ⟨l, hl, hLogT, hlb, q, hQMax, hlq, hBranchBound⟩ :=
    hG3 K T (8 * finrank ℚ K * (h + 9)) hTPow5 hS0 hLogSumBound9
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hB := aux_bound_of_degree_discr (finrank ℚ K) (discr K).natAbs h Module.finrank_pos hD hh
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcast] at hB
  have hMuAux2 : (l : ℝ) ≤ heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have hLogTwo3 : l ≠ 2 := fun e => hLogT (by rw [hT, e]; simp)
  have hLogBound9 : l ≠ 3 := fun e => hLogT (by rw [hT, e]; simp)
  have hLogBound10 : 5 ≤ l := by
    by_contra hlt
    have hTwoPow4 := hl.two_le
    interval_cases l
    · exact hLogTwo3 rfl
    · exact hLogBound9 rfl
    · exact absurd hl (by norm_num)
  by_cases hLogHeight2 : l = p
  · left
    rw [← hLogHeight2]
    exact hMuAux2
  · right
    have hqNeBot : q ≠ ⊥ := by
      intro e
      rw [e, Ideal.absNorm_bot] at hBranchBound
      exact hl.ne_zero hBranchBound.symm
    refine ⟨l, ⟨q, hQMax.isPrime, hqNeBot⟩, hl, hLogBound10, hLogHeight2, hMuAux2, hBranchBound, fun k => ?_⟩
    by_contra hk
    obtain ⟨l', hlPrimeMem2, hlPrimeSpec⟩ := hSApply k ⟨q, hQMax.isPrime, hqNeBot⟩ hk
    have hlPrimeMemT := hsub k hlPrimeMem2
    exact distinct_primes_not_in_proper_ideal hQMax.ne_top hl (hTPow5 l' hlPrimeMemT) (fun e => hLogT (e ▸ hlPrimeMemT)) hlq hlPrimeSpec

end ArithmeticResults
