/- Reading edition
Relates iterates of the linear recurrence shift map to the recursively defined sequence,
establishing that it matches its initial values, satisfies the recurrence, and is uniquely
determined by them.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

private lemma rec_step_iterate_coord_shift (N : ℕ) (c u0 : Fin N → ℤ) (j : ℕ) :
    ∀ (k : ℕ) (hj : j < N),
      (reverseStateRecurrenceStep N c)^[k] u0 ⟨j, hj⟩ = (reverseStateRecurrenceStep N c)^[k + j] u0 ⟨0, by omega⟩ := by
  induction j with
  | zero => intro k hj; rfl
  | succ j ih =>
    intro k hj
    have h1 : (reverseStateRecurrenceStep N c)^[k + 1] u0 ⟨j, by omega⟩ = (reverseStateRecurrenceStep N c)^[k] u0 ⟨j + 1, hj⟩ := by
      rw [Function.iterate_succ_apply']
      simp [reverseStateRecurrenceStep, hj]
    rw [← h1, ih (k + 1) (by omega)]
    rw [show k + 1 + j = k + (j + 1) by omega]

private lemma iterate_rec_step_eq_rec_seq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) (j : Fin N) :
    (reverseStateRecurrenceStep N c)^[k] u0 j = reverseStateRecurrenceTerm N c u0 (k + j) := by
  have hN : 0 < N := by have := j.2; omega
  simp only [reverseStateRecurrenceTerm, hN, ↓reduceDIte]
  rw [← rec_step_iterate_coord_shift N c u0 j k j.2]

theorem rec_seq_initial_recurrence_unique : RecSeqCharAndUniquenessSpec := by
  refine ⟨fun N c u0 => ⟨fun k => ?_, fun k => ?_⟩, ?_⟩
  · have h := iterate_rec_step_eq_rec_seq N c u0 0 k
    simpa using h.symm
  · rcases N with _ | n
    · simp [reverseStateRecurrenceTerm]
    · have h1 := iterate_rec_step_eq_rec_seq (n + 1) c u0 (k + 1) (Fin.last n)
      rw [Function.iterate_succ_apply'] at h1
      simp only [Fin.val_last, show k + 1 + n = k + (n + 1) by omega] at h1
      rw [← h1]
      simp only [reverseStateRecurrenceStep, Fin.val_last, lt_irrefl, dite_false, Int.cast_id]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iterate_rec_step_eq_rec_seq]
  · intro R _ N c s t hs ht h0
    funext k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < N
      · exact h0 k hk
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + N := ⟨k - N, by omega⟩
        rw [hs m, ht m]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih _ (by have := i.rev.2; omega)]

end ArithmeticCore.Roth2.Subspace2
