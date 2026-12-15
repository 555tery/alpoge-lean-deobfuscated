/- Reading edition
Derives a positive-density corollary from the parametric squarefree count. Uses that the
fourth parametric constant is at least one and the numerical fact that 6/π² exceeds one
half.
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

open Finset Real

private theorem one_le_fourthConst (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) :
    1 ≤ squarefreeIntervalThreshold K a b := by
  unfold squarefreeIntervalThreshold powerFreeIntervalThreshold univariateSquareTailThreshold
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem half_lt_six_div_pi_sq : (1 : ℝ) / 2 < 6 / π ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpos := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem positive_density_from_bounds : SquarefreeExistenceFromCount := by
  intro hCount K hK a N L hN hNLe hLocalData8
  have hbound := hCount K hK a 1 N L hN hNLe hLocalData8
  have hN1 : 1 ≤ N := le_trans (one_le_fourthConst K a 1) hN
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      rw [zero_pow (Nat.succ_ne_zero a)] at hNLe
      omega
    · exact h0
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra hNonzero
  push Not at hNonzero
  have hempty : {m ∈ Ioc N (N + L) | Squarefree m} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun m hm hsq => hNonzero m hm hsq
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_pos (by positivity)] at hbound
  have hlt : (1 : ℝ) / 2 * L < 6 / π ^ 2 * L :=
    mul_lt_mul_of_pos_right half_lt_six_div_pi_sq hLr
  have hb : (L : ℝ) / ((1 : ℕ) + 1) = 1 / 2 * L := by norm_num; ring
  rw [hb] at hbound
  linarith

end ArithmeticResults.PolynomialSieveBounds
