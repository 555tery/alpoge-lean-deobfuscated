/- Reading edition
Rewrites n! + 1 = m² as m = 2k + 1 with n! = 4k(k+1), then derives the stated finiteness
consequence under radical hypotheses.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem factorial_succ_sq_form {n m : ℕ} (h : n.factorial + 1 = m ^ 2) :
    ∃ k : ℕ, 0 < k ∧ m = 2 * k + 1 ∧ n.factorial = 4 * (k * (k + 1)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h' : n.factorial + 1 = 4 * k ^ 2 := by rw [h]; ring
    rcases le_or_gt n 1 with hn | hn
    · have := Nat.factorial_eq_one.2 hn
      omega
    · have := Nat.dvd_factorial two_pos hn
      omega
  · refine ⟨k, Nat.pos_of_ne_zero fun hk => Nat.factorial_ne_zero n ?_, rfl, by nlinarith [h]⟩
    subst hk
    simpa using h

theorem factorial_succ_square_consequence : FactorialSquareBoundOfNaturalAbc := by
  rintro ⟨-, -, -, hdvd⟩ hprim ε K hε habc n m h
  obtain ⟨k, hk, rfl, hfac⟩ := factorial_succ_sq_form h
  have hMemRadical : abcRadical (k * 1 * (k + 1)) ≤ 4 ^ n := by
    exact (hdvd _ _ ⟨4, by rw [hfac]; ring⟩ (Nat.factorial_ne_zero n)).trans
      (hprim _ _ (Nat.factorial_ne_zero n) fun p hp hpn => hp.dvd_factorial.1 hpn)
  have hab := habc k 1 (k + 1) hk one_pos (Nat.coprime_one_right k) rfl
  have hPowBound8 : (abcRadical (k * 1 * (k + 1)) : ℝ) ^ (1 + ε) ≤ (4 : ℝ) ^ ((n : ℝ) * (1 + ε)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (mod_cast hMemRadical) (by linarith)
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hK).le
      (Real.rpow_nonneg (Nat.cast_nonneg (abcRadical (k * 1 * (k + 1)))) (1 + ε))
    push_cast at hab
    linarith
  push_cast at hab ⊢
  nlinarith [mul_le_mul_of_nonneg_left hPowBound8 hK]

end ArithmeticResults
