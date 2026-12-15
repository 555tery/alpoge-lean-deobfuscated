/- Reading edition
Specializes the polynomial power-free counting estimate to X and exponent two, identifying
its integer count with the natural squarefree count and using density 6/π².
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset Real

private lemma two_free_intCast_iff_squarefree {m : ℕ} (hm : m ≠ 0) :
    IsPowerFree 2 (m : ℤ) ↔ Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  refine ⟨fun h p hp hdvd => h.2 p hp ?_, fun h => ⟨by exact_mod_cast hm, fun p hp hdvd => ?_⟩⟩
  · rw [sq]
    exact_mod_cast hdvd
  · refine h p hp ?_
    rw [sq] at hdvd
    exact_mod_cast hdvd

open scoped Classical in
private lemma power_free_count_X_two_eq_squarefree (N L : ℕ) :
    powerFreeIntervalCount X 2 N L = #{m ∈ Ioc N (N + L) | Squarefree m} := by
  unfold powerFreeIntervalCount
  symm
  refine Finset.card_nbij' (fun m : ℕ => (m : ℤ)) Int.toNat ?_ ?_ ?_ ?_
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    refine ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, ?_⟩
    rw [eval_X, two_free_intCast_iff_squarefree (by omega)]
    exact h3
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    have h0 : (0 : ℤ) ≤ m := by omega
    have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h0
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [eval_X, ← hcast, two_free_intCast_iff_squarefree (by omega)] at h3
    exact h3
  · intro m _
    simp
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm
    exact Int.toNat_of_nonneg (by omega)

private lemma abs_coeff_X_le_one2 (i : ℕ) : |(X : ℤ[X]).coeff i| ≤ ((1 : ℕ) : ℤ) := by
  rw [coeff_X]
  split_ifs <;> simp

theorem squarefree_count_of_power_free_count : SquarefreeCountFromPowerFreeCount := by
  intro hLatticeNorm hVal2 K hK a b N L hN hLow4 hHigh
  have hsep : ((X : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
    rw [Polynomial.map_X]
    exact separable_X
  have hN' : powerFreeIntervalThreshold K (X : ℤ[X]).natDegree 1 2 a b ≤ N := by
    rw [natDegree_X]
    exact hN
  have h := hLatticeNorm K hK X hsep 1 abs_coeff_X_le_one2 2 le_rfl a b N L hN' hLow4 hHigh
  rw [power_free_count_X_two_eq_squarefree, show powerFreeDensity2 X 2 = 6 / π ^ 2 from hVal2] at h
  convert h using 5

end ArithmeticResults.PolynomialSieveBounds
