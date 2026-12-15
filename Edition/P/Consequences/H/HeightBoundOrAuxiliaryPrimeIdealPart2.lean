/- Reading edition
Uses a prime existence hypothesis and height bounds on four nonzero elements to bound pⁱ⁄⁴
or find a small prime ideal of prime norm where all four orders vanish.
-/

module
public import P.Consequences.S.SmallPrimeAvoidingFourElementsPart4
public import P.Consequences.Q.QuarterPowerHeightDiscriminantBoundsPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem fourth_root_bound_or_aux_prime (hG3 : SmallSplitPrimeOutsideSet) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K)
    (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456)
    (p : ℕ) (hp : p.Prime) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ K * heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h *
      (h + log p ^ 3) ∨
    (1000 ≤ p ∧ ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧
      (l : ℝ) ≤ heightDiscriminantFactor (finrank ℚ K) |(discr K : ℝ)| h ∧ (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) ∧
      Ideal.absNorm q.asIdeal = l ∧ ∀ k, projectiveVanishingOrder q (x k) = 0) := by
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hcast]
  have hp2 := hp.two_le
  by_cases hpThreshold : p < 1000
  · exact Or.inl (quarter_power_bound_of_lt_thousand _ _ h p hd hD hh hp2 hpThreshold)
  replace hpThreshold := not_lt.mp hpThreshold
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpp : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = p := Real.rpow_one _
  rcases le_bound_or_exists_prime_of_zero_orders hG3 x hx h hh hsum p with hMonic | ⟨l, q, hl, hLogBound10,
      hLogHeight2, hMuAux2, hBranchBound, hunit⟩
  · rw [← hcast] at hMonic
    left
    apply quarter_power_bound_of_factor_bound _ _ h p hd hD hh hp2
    linarith
  · rw [← hcast] at hMuAux2
    by_cases h3 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * l
    · left
      apply quarter_power_bound_of_factor_bound _ _ h p hd hD hh hp2
      linarith
    · replace h3 := not_le.mp h3
      exact Or.inr ⟨hpThreshold, l, q, hl, hLogBound10, hLogHeight2, hMuAux2, h3, hBranchBound, hunit⟩

end ArithmeticResults
