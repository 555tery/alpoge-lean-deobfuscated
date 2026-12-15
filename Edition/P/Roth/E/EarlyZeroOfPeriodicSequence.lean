/- Reading edition
Shows that an eventually periodic integer sequence with a zero has a zero within the
preperiod plus one period. Applies this to recurrences reduced modulo an integer.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

private theorem zero_within_bound_of_periodic {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hf : ZerosPeriodicStrictlyAfter f L B) {k : ℕ} (hk : f k = 0) : ∃ k' ≤ B + L, f k' = 0 := by
  by_cases hkle : k ≤ B + L
  · exact ⟨k, hkle, hk⟩
  · have hCongr3 := Nat.mod_lt (k - (B + 1)) hL
    refine ⟨B + 1 + (k - (B + 1)) % L, by omega, ?_⟩
    refine (hf _ _ (by omega) (by omega) ?_).2 hk
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : B + 1 ≤ k)]

theorem early_zero_of_modular_periodicity : SkolemBoundOfPeriodicZerosSpec := by
  intro P B hper N M c u0 hc hu ⟨k, hk⟩
  obtain ⟨hP, hDataZ⟩ := hper N M c u0 hc hu
  exact zero_within_bound_of_periodic hP hDataZ hk

end ArithmeticCore.Roth2.Subspace2
