/- Reading edition
Proves monotonicity of the torsion bound and that a term is dominated by a double range
sum, then assembles integer root, height and splitting inputs into a recurrence zero
bound.
-/

module
public import P.Roth.S.SkolemProblemSpecifications
public import P.Roth.N.NumberFieldTorsionOrderBound

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

private theorem torsion_bound_mono {a b : ℕ} (h : a ≤ b) : torsionBound2 a ≤ torsionBound2 b := by
  unfold torsionBound2
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem le_double_range_sum (f : ℕ → ℕ → ℕ) {n d N D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    f n d ≤ ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (D + 1), f n d :=
  (Finset.single_le_sum (f := fun d => f n d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun n => ∑ d ∈ Finset.range (D + 1), f n d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))

theorem recurrence_zero_bound_of_inputs : ExpPolyResidueCollapseReduction := by
  intro A C hInt hH hSplit4 hA hC K _ _ N M n α P hd hn hinj hNonzero hα hgen hdeg hSelection r m hr hm hz m'
  have hL : 0 < skolemResiduePeriod N := Nat.factorial_pos _
  obtain ⟨Lt, hLtPos, hFamily, hVanish2⟩ := exists_bounded_torsion_exponent K
  have hDivEq2 : Lt ∣ skolemResiduePeriod N := Nat.dvd_factorial hLtPos (hFamily.trans (torsion_bound_mono hd))
  have hRootPeriod : ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ skolemResiduePeriod N = 1 := by
    intro ζ h
    obtain ⟨q, hq⟩ := hDivEq2
    rw [hq, pow_mul, hVanish2 ζ h, one_pow]
  obtain ⟨n', β, Q, hn', hβ, hQNonneg, hQAux, hBetaBound, hQb, heq⟩ :=
    hSplit4 K N M (skolemResiduePeriod N) (polyCoeffBound N M) n α P hn hinj hNonzero hα hdeg hSelection hL hRootPeriod r hr
  rw [heq] at hz ⊢
  rcases Nat.eq_zero_or_pos n' with rfl | hpos
  · simp [exponentialPolynomialValue]
  exfalso
  have hN : 0 < N := by omega
  have hR1 : 1 ≤ zeroThreshold N M := by
    unfold zeroThreshold zeroSetConst polyCoeffBound
    have := Nat.factorial_pos N
    exact Nat.succ_le_of_lt (by positivity)
  have hRBound10 : (1 : ℝ) ≤ zeroThreshold N M := by exact_mod_cast hR1
  have hMBound2 : (levelBound A C N M : ℝ) < m := by exact_mod_cast hm
  unfold levelBound at hMBound2
  push_cast at hMBound2
  by_cases imported_bound_spec : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
  · have := hInt K (zeroThreshold N M) (Q ⟨0, hpos⟩) (hQNonneg _) hRBound10 (hQb _) m (imported_bound_spec _)
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    have h0 : (0 : ℝ) ≤ (sumConstA A N : ℝ) * (1 + skolemResiduePeriod N * (M + 1) + N * zeroThreshold N M +
      sumConstC C N * (M + 2)) := by positivity
    linarith
  · push Not at imported_bound_spec
    have hb := hA n' N _ K rfl β Q hβ (fun i => (hQAux i).le) m
      (by simpa [exponentialPolynomialValue] using hz) imported_bound_spec
    have hlog : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have h1 : formHeight2 β ≤ skolemResiduePeriod N * (M + 1 : ℝ) := by
      refine (hH K n' _ β (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos M)) hBetaBound).trans ?_
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (hlog _ (by positivity)) (by positivity)
    have h2 : ∑ i, formHeight2 (fun j : Fin (N + 1) => (Q i).coeff j) ≤ N * (zeroThreshold N M : ℝ) := by
      calc _ ≤ ∑ _i : Fin n', (zeroThreshold N M : ℝ) := Finset.sum_le_sum fun i _ =>
            (hH K _ _ _ hRBound10 fun j => hQb i j).trans (hlog _ (by linarith))
        _ = n' * (zeroThreshold N M : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.trans hn) (by linarith)
    have h3 : Real.log |(discr K : ℝ)| ≤ sumConstC C N * (M + 2 : ℝ) := by
      have hα' : formHeight2 α ≤ M + 1 :=
        (hH K n ((M : ℝ) + 1) α (le_add_of_nonneg_left (Nat.cast_nonneg M)) hα).trans (hlog _ (by positivity))
      refine (hC n _ K rfl α hgen).trans ?_
      have hc : (C n (Module.finrank ℚ K) : ℝ) ≤ sumConstC C N := by
        exact_mod_cast le_double_range_sum C hn hd
      calc _ ≤ (C n (Module.finrank ℚ K) : ℝ) * (M + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have ha : (A n' N (Module.finrank ℚ K) : ℝ) ≤ sumConstA A N := by
      exact_mod_cast le_double_range_sum (fun n d => A n N d) (hn'.trans hn) hd
    have h4 : (A n' N (Module.finrank ℚ K) : ℝ) * (1 + exponentialPolynomialHeight N β Q + Real.log |(discr K : ℝ)|) ≤
        (sumConstA A N : ℝ) * (1 + skolemResiduePeriod N * (M + 1) + N * zeroThreshold N M +
      sumConstC C N * (M + 2)) :=
      (mul_le_mul_of_nonneg_left (by unfold exponentialPolynomialHeight; linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    simp only [Int.cast_natCast, Nat.abs_cast] at hb
    linarith

end ArithmeticCore.Roth2.Subspace2
