/- Reading edition
Shows that when the last recurrence coefficient vanishes, the shifted sequence satisfies
the shorter recurrence obtained by dropping that coefficient, via iterates of the shift
map.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

private lemma rec_step_succ_of_last_coeff_zero (N : ℕ) (c v : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (j : Fin N) :
    reverseStateRecurrenceStep (N + 1) c v j.succ = reverseStateRecurrenceStep N (fun i => c i.castSucc) (fun i => v i.succ) j := by
  unfold reverseStateRecurrenceStep
  by_cases h : j.val + 1 < N
  · have h' : j.succ.val + 1 < N + 1 := by simp only [Fin.val_succ]; omega
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
  · have h' : ¬ (j.succ.val + 1 < N + 1) := by simp only [Fin.val_succ]; omega
    rw [dite_eq_right h', dite_eq_right h, Fin.sum_univ_castSucc, hc, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.rev_castSucc]

private lemma iterate_rec_step_succ_of_last_zero (N : ℕ) (c u0 : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (k : ℕ) (j : Fin N) :
    (reverseStateRecurrenceStep (N + 1) c)^[k] u0 j.succ =
      (reverseStateRecurrenceStep N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hFun : (reverseStateRecurrenceStep N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) =
        fun i => (reverseStateRecurrenceStep (N + 1) c)^[k] u0 i.succ := funext fun i => (ih i).symm
    rw [hFun]
    exact rec_step_succ_of_last_coeff_zero N c _ hc j

theorem rec_seq_succ_of_last_coeff_zero : RecSeqTrailingZeroShiftSpec := by
  intro N c u0 hc k
  cases N with
  | zero =>
    have h0 : c 0 = 0 := hc
    simp [reverseStateRecurrenceTerm, Function.iterate_succ_apply', reverseStateRecurrenceStep, h0]
  | succ n =>
    have hpos : 0 < n + 1 + 1 := by omega
    have hPos4 : 0 < n + 1 := by omega
    rw [reverseStateRecurrenceTerm, reverseStateRecurrenceTerm, dite_eq_left hpos, dite_eq_left hPos4, Function.iterate_succ_apply',
      ← iterate_rec_step_succ_of_last_zero (n + 1) c u0 hc k ⟨0, hPos4⟩]
    unfold reverseStateRecurrenceStep
    split_ifs with h
    · rfl
    · simp at h

end ArithmeticCore.Roth2.Subspace2
