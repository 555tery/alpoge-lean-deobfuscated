/- Reading edition
Combines discriminant, depth, and sieve bounds to prove the top-level squarefree counting
statement. Elementary inequalities show the window length dominates the prime-power
product sizes once N is large.
-/

module

public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

private lemma eighteen_bound_le_depth (d H b : ℕ) : 18 * (d + 1) * (b + 1) ≤ univariatePrimeCutoff d H b :=
  Nat.le_add_left _ _

private lemma discBound_add_deg_le_depth (d H b : ℕ) :
    univariateBezoutBound d H + d ≤ univariatePrimeCutoff d H b := by
  unfold univariatePrimeCutoff
  have : d ≤ 18 * (d + 1) * (b + 1) := by nlinarith
  omega

private lemma depth_power_le_length (K : ℕ → ℕ → ℕ → ℕ) {d H k a b N L : ℕ}
    (hN : powerFreeIntervalThreshold K d H k a b ≤ N) (hNLe : N ≤ L ^ (a + 1)) :
    3 * (b + 1) * 4 ^ (k * univariatePrimeCutoff d H b) ≤ L := by
  have h : (3 * (b + 1) * 4 ^ (k * univariatePrimeCutoff d H b)) ^ (a + 1) ≤ L ^ (a + 1) :=
    le_trans (le_trans (Nat.le_add_left _ _) hN) hNLe
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero a)).1 h

open scoped Classical in
theorem top_level_count_assembly : PowerFreeCountFromSieveEstimates := by
  intro hTailContraction hCountBound6 hSBound2 K hK f hf H hH k hk a b N L hN hNLe hLocalData8
  have hzAux := discBound_add_deg_le_depth f.natDegree H b
  have hDepthLower4 := eighteen_bound_le_depth f.natDegree H b
  have hper := depth_power_le_length K hN hNLe
  obtain ⟨hDiffNonneg4, hDiffLe2⟩ := hTailContraction f hf H hH k hk (univariatePrimeCutoff f.natDegree H b) hzAux
  have hTLe4 := hSBound2 K hK f hf H hH a b N L (le_trans (Nat.le_add_right _ _) hN) hNLe hLocalData8
  have hE := abs_le.1 (hCountBound6 f k (univariatePrimeCutoff f.natDegree H b) N L)
  set z := univariatePrimeCutoff f.natDegree H b with hz
  set d := f.natDegree with hd
  set P : ℝ := ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k) with hP
  set c := powerFreeDensity2 f k with hc
  have hKeyLe : (powerFreeIntervalCount f k N L : ℝ) ≤
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) := by
    unfold powerFreeIntervalCount
    refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, fun p hp => hm.2.2 p hp.2⟩
  have hG0 : (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) ≤ (powerFreeIntervalCount f k N L : ℝ) +
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) := by
    suffices key : #{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} ≤ #{m ∈ Ioc (N : ℤ) (N + L) | IsPowerFree k (f.eval m)} +
        #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} by
      unfold powerFreeIntervalCount
      exact_mod_cast key
    refine le_trans (card_le_card fun m hm => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hm ⊢
    obtain ⟨hIntegralAux, hMG⟩ := hm
    by_cases hpf : IsPowerFree k (f.eval m)
    · exact Or.inl ⟨hIntegralAux, hpf⟩
    · refine Or.inr ⟨hIntegralAux, ?_⟩
      by_cases h0 : f.eval m = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ f.eval m := by
          by_contra hNonzero
          push Not at hNonzero
          exact hpf ⟨h0, hNonzero⟩
        obtain ⟨p, hp, hWeightEq⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hWeightEq⟩
        by_contra hpz
        push Not at hpz
        exact hMG p ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩ hWeightEq
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hLBound : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hPeriod7 : 3 * ((b : ℝ) + 1) * 4 ^ (k * z) ≤ L := by exact_mod_cast hper
  have h4 : (4 : ℝ) ^ (k * z) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hZLower4 : 18 * ((d : ℝ) + 1) * ((b : ℝ) + 1) ≤ z := by exact_mod_cast hDepthLower4
  have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) hZLower4
  have hzDist : (d : ℝ) / z * L ≤ (L : ℝ) / (18 * ((b : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    have : 18 * (d : ℝ) * ((b : ℝ) + 1) ≤ z := by nlinarith
    nlinarith
  have hDiffMulLe : (P - c) * L ≤ (d : ℝ) / z * L := mul_le_mul_of_nonneg_right hDiffLe2 hLBound
  have hDiffMulNonneg : 0 ≤ (P - c) * L := mul_nonneg hDiffNonneg4 hLBound
  have e3 : (L : ℝ) / (3 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 3 := by
    rw [div_div, mul_comm (3 : ℝ)]
  have hRewrite27 : (L : ℝ) / (18 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 18 := by
    rw [div_div, mul_comm (18 : ℝ)]
  have hLP : (L : ℝ) * P = c * L + (P - c) * L := by ring
  rw [e3] at h4 hTLe4
  rw [hRewrite27] at hzDist
  rw [abs_le]
  constructor <;> linarith

end ArithmeticResults.PolynomialSieveBounds
