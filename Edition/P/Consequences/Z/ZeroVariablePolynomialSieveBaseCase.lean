/- Reading edition
Establishes the zero-variable counting base case by reducing evaluation to constant
coefficients and showing that a nonzero exceptional count forces the cutoff below the
coefficient bound.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Finset

private theorem exists_ne_zero_of_no_common_factor {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : CoprimeOverRat G) : ∃ i, G i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact not_isUnit_zero (hG 0 fun i => by simp [h i])

private theorem eval_fin_zero_eq_coeff_zero (P : MvPolynomial (Fin 0) ℤ) (x : Fin 0 → ℤ) :
    MvPolynomial.eval x P = P.coeff 0 := by
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval_sum]
  have hsub : P.support ⊆ {0} := fun m _ => by
    simp [Subsingleton.elim m 0]
  rw [Finset.sum_subset hsub (fun m _ hm => by simp_all)]
  simp

private theorem eq_zero_of_fin_zero_coeff_zero (P : MvPolynomial (Fin 0) ℤ)
    (h : P.coeff 0 = 0) : P = 0 := by
  ext m
  simp [Subsingleton.elim m 0, h]

private theorem card_fin_zero_box (lo hi : Fin 0 → ℤ) : #(Icc lo hi) = 1 := by
  simp [Pi.card_Icc]

private theorem cutoff_lt_height_of_count_ne_zero {s : ℕ}
    {G : Fin s → MvPolynomial (Fin 0) ℤ} {e H : ℕ} (hG : CoprimeOverRat G)
    (hsize : ∀ i, DegreeHeightBound e H (G i)) {z : ℕ} {lo hi : Fin 0 → ℤ}
    (hc : largeCommonPrimeCount G z lo hi ≠ 0) : z < H := by
  classical
  obtain ⟨i, hiBound3⟩ := exists_ne_zero_of_no_common_factor hG
  unfold largeCommonPrimeCount at hc
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hc
  obtain ⟨-, p, hp, hFAux6, hdvd⟩ := Finset.mem_filter.mp hx
  have hc0 : (G i).coeff 0 ≠ 0 := fun h => hiBound3 (eq_zero_of_fin_zero_coeff_zero _ h)
  have hpc : (p : ℤ) ∣ (G i).coeff 0 := by simpa [eval_fin_zero_eq_coeff_zero] using hdvd i
  have hle : p ≤ ((G i).coeff 0).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp hpc)
  have hH : ((G i).coeff 0).natAbs ≤ H := by
    have := (hsize i).2 0
    rw [Int.abs_eq_natAbs] at this
    omega
  omega

theorem zero_variable_sieve_base_case : CommonPrimeSieveBase := by
  intro s G e H hG hsize a z hz X _ lo hi _
  have hB : #(Icc lo hi) = 1 := card_fin_zero_box lo hi
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz
  have hconst : commonPrimeSieveConstant 0 s e H a = H := rfl
  rw [hB, hconst]
  have hle : largeCommonPrimeCount G z lo hi ≤ 1 := by
    classical
    calc largeCommonPrimeCount G z lo hi ≤ #(Icc lo hi) := by
          unfold largeCommonPrimeCount
          convert Finset.card_filter_le _ _
      _ = 1 := hB
  rcases Nat.eq_zero_or_pos (largeCommonPrimeCount G z lo hi) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Nat.cast_one, mul_one]
    positivity
  · have hHEval2 : z < H := cutoff_lt_height_of_count_ne_zero hG hsize hpos.ne'
    have h1 : (largeCommonPrimeCount G z lo hi : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : (1 : ℝ) ≤ (H : ℝ) / z := by
      rw [le_div_iff₀ hzpos, one_mul]
      exact_mod_cast hHEval2.le
    simpa using h1.trans h2

end ArithmeticResults.PolynomialSieveBounds
