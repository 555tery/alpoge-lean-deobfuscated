/- Reading edition
Proves the scaling formula for homogeneous polynomial evaluation under division and
specializes a general bound to obtain algebraically independent ratios with valuation
witnesses.
-/

import P.Arithmetic.V.ValuationControlledHeightReductions

noncomputable section

namespace ArithmeticCore.DoubleExpInput

open MvPolynomial HeightTransfer2

theorem aeval_div_of_isHomogeneous {K : Type} [Field K] {N e : ℕ} {P : MvPolynomial (Fin N) ℤ}
    (hP : P.IsHomogeneous e) (x : Fin N → K) (c : K) : aeval (fun i => x i / c) P = aeval x P / c ^ e := by
  simp only [aeval_def, eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i, s i = e := by
    have h := hP (mem_support_iff.1 hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [← hdeg]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem volume_witnesses_of_general_bound : VolumeControlForHomogeneousSites := by
  intro hB M r e X B hn hhom hgen
  refine hB M r (M + 1) r e X B ℚ (fun j => map (algebraMap ℤ ℚ) (B j)) X.x hn hgen fun O b hb hoff => ?_
  intro b' hb' hi'
  obtain ⟨j, hj⟩ := hoff
  refine ⟨j, ?_⟩
  rw [aeval_div_of_isHomogeneous (hhom j)] at hj
  have hWitness : ∀ {a c : Fin (M + 1)}, X.x c ≠ 0 → X.x a / X.x c ∈ O →
      O.valuation (X.x a) ≤ O.valuation (X.x c) := by
    intro a c hc h
    rw [← O.valuation_le_one_iff, map_div₀] at h
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc))).1 h
  have heq : O.valuation (X.x b) = O.valuation (X.x b') := le_antisymm (hWitness hb' (hi' b)) (hWitness hb.2.1 (hb.2.2 b'))
  rw [aeval_map_algebraMap, map_div₀, map_pow, ← heq, ← map_pow, ← map_div₀, hj]

end ArithmeticCore.DoubleExpInput
