/- Reading edition
Bounds the cumulative cutoff plus one period by an explicit expression in the order and
input size. Any recurrence with a zero then has one at or below this bound.
-/

import P.Roth.E.ExplicitSubspaceTowerBound
import P.Roth.S.SubspaceArithmeticCorollaries
import P.Roth.S.SkolemReductionAssembly

namespace ArithmeticCore.Roth2.Subspace2
open ArithmeticCore.E

def explicitSkolemSearchBound (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ StatementData.expTower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

namespace ExplicitConstantsForm2

theorem sum_range_succ_le_mul {f : ℕ → ℕ} {m c : ℕ} (h : ∀ i ≤ m, f i ≤ c) :
    ∑ i ∈ Finset.range (m + 1), f i ≤ (m + 1) * c := by
  have := Finset.sum_le_card_nsmul (Finset.range (m + 1)) f c fun i hi =>
    h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  simpa using this

theorem pow_le_pow_of_le_of_pos {a b m n : ℕ} (hab : a ≤ b) (hmn : m ≤ n) (hb : 0 < b) :
    a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left hab m).trans (Nat.pow_le_pow_right hb hmn)

theorem self_pow_pos (N : ℕ) : 0 < N ^ N := by
  rcases N.eq_zero_or_pos with rfl | h
  · simp
  · exact pow_pos h N

theorem self_pow_mono {N' N : ℕ} (h : N' ≤ N) : N' ^ N' ≤ N ^ N := by
  rcases N'.eq_zero_or_pos with rfl | h'
  · rw [pow_zero]
    exact Nat.succ_le_of_lt (self_pow_pos N)
  · exact pow_le_pow_of_le_of_pos h h (h'.trans_le h)

theorem explicit_rec_bound_mono {n e d n' e' d' : ℕ} (hn : n ≤ n') (he : e ≤ e') (hd : d ≤ d') :
    explicitRecBound n e d ≤ explicitRecBound n' e' d' := by
  unfold explicitRecBound
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (TowerArith.tower_mono10 4 (by omega)))

theorem skolem_period_mono {N' N : ℕ} (h : N' ≤ N) : skolemResiduePeriod N' ≤ skolemResiduePeriod N := by
  unfold skolemResiduePeriod torsionBound2
  exact Nat.factorial_le (pow_le_pow_of_le_of_pos (Nat.mul_le_mul_left 2 (Nat.factorial_le h))
    (Nat.add_le_add_right (Nat.factorial_le h) 1) (Nat.mul_pos two_pos (Nat.factorial_pos N)))

theorem factorial_power_bound_mono {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    polyCoeffBound N' M ≤ polyCoeffBound N M := by
  unfold polyCoeffBound
  exact Nat.mul_le_mul (Nat.factorial_le h) (pow_le_pow_of_le_of_pos
    (Nat.mul_le_mul (self_pow_mono h) (Nat.pow_le_pow_right (Nat.succ_pos M) h)) h
    (Nat.mul_pos (self_pow_pos N) (pow_pos (Nat.succ_pos M) N)))

theorem skolem_aux_bound_mono {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    zeroThreshold N' M ≤ zeroThreshold N M := by
  unfold zeroThreshold zeroSetConst
  have hL := skolem_period_mono h
  have hLBound : 0 < 2 * skolemResiduePeriod N := Nat.mul_pos two_pos (Nat.factorial_pos _)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h 2)
    (Nat.pow_le_pow_right (Nat.succ_pos M) hL))
    (pow_le_pow_of_le_of_pos (Nat.mul_le_mul_left 2 hL) h hLBound)) (factorial_power_bound_mono M h)

theorem rec_bound_sum_le {N' N : ℕ} (h : N' ≤ N) :
    sumConstA explicitRecBound N' ≤ (N + 1) * ((N.factorial + 1) * explicitRecBound N N N.factorial) := by
  unfold sumConstA
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), explicitRecBound n N' d
      ≤ (N' + 1) * ((N'.factorial + 1) * explicitRecBound N N N.factorial) :=
        sum_range_succ_le_mul fun n hn => sum_range_succ_le_mul fun d hd =>
          explicit_rec_bound_mono (hn.trans h) h (hd.trans hF)
    _ ≤ (N + 1) * ((N.factorial + 1) * explicitRecBound N N N.factorial) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem cube_bound_sum_le {N' N : ℕ} (h : N' ≤ N) :
    sumConstC cubicDegreeBound N' ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) := by
  unfold sumConstC
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), cubicDegreeBound n d
      ≤ (N' + 1) * ((N'.factorial + 1) * (2 * N.factorial ^ 3)) :=
        sum_range_succ_le_mul fun n _ => sum_range_succ_le_mul fun d hd =>
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hd.trans hF) 3)
    _ ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem skolem_threshold_le {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    levelBound explicitRecBound cubicDegreeBound N' M ≤
      (N + 1) * ((N.factorial + 1) * explicitRecBound N N N.factorial) *
        (1 + skolemResiduePeriod N * (M + 1) + N * zeroThreshold N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        zeroThreshold N M + 1 := by
  unfold levelBound
  have h1 := rec_bound_sum_le h
  have h2 := cube_bound_sum_le h
  have h3 := skolem_period_mono h
  have h4 := skolem_aux_bound_mono M h
  gcongr

theorem skolem_bound_le_explicit (N M : ℕ) :
    zeroSearchCutoff explicitRecBound cubicDegreeBound N M ≤ explicitSkolemSearchBound N M := by
  have hs : zeroPeriodicityCutoff explicitRecBound cubicDegreeBound N M ≤
      (N + 1) * (skolemResiduePeriod N * ((N + 1) * ((N.factorial + 1) * explicitRecBound N N N.factorial) *
        (1 + skolemResiduePeriod N * (M + 1) + N * zeroThreshold N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        zeroThreshold N M + 1 + 1)) + N := by
    unfold zeroPeriodicityCutoff
    exact Nat.add_le_add_right (sum_range_succ_le_mul fun N' hN' =>
      Nat.mul_le_mul (skolem_period_mono hN') (Nat.add_le_add_right (skolem_threshold_le M hN') 1)) N
  unfold zeroSearchCutoff
  exact Nat.add_le_add_right hs _

end ExplicitConstantsForm2

theorem first_zero_within_explicit_bound : FirstZeroWithinBound explicitSkolemSearchBound := fun N M c u0 hc hu hz => by
  obtain ⟨k, hk, h⟩ := skolem_bound_of_bounds explicitRecBound cubicDegreeBound explicit_rec_bound_valid cube_bound_valid
    N M c u0 hc hu hz
  exact ⟨k, hk.trans (ExplicitConstantsForm2.skolem_bound_le_explicit N M), h⟩

end ArithmeticCore.Roth2.Subspace2
