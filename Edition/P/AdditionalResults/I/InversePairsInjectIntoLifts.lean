/- Reading edition
Shows that summing inverse pair counts over admissible lower left entries congruent to the
given entry bounds from below the number of bounded determinant one integer lifts.
-/

module
public import P.AdditionalResults.S.SL2LiftCounting

@[expose] public section

namespace SL2LiftCounting

theorem sum_inversePairCount_le_count {p : ℕ} (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (hg : g.det = 1)
    (hc₀ : IsUnit (g 1 0)) {T : ℕ} (s : Finset ℕ)
    (hs : ∀ c ∈ s, 2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = g 1 0) :
    ∑ c ∈ s, inversePairCount p c (g 0 0) (g 1 1) ≤ boundedLiftCount2 p g T := by
  classical
  unfold boundedLiftCount2 inversePairCount
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun x => ![![(x.2.1 : ℤ), ((x.2.1 * x.2.2 - 1) / x.1 : ℕ)], ![(x.1 : ℤ), (x.2.2 : ℤ)]]) ?_ ?_
  · rintro ⟨c, a, d⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨hcs, ⟨ha, hd⟩, hCongr3, hPowAux4, htd⟩ := hx
    obtain ⟨hcBound3, hCLogT, hcg⟩ := hs c hcs
    have hDep2 : 1 ≤ a * d := by
      rcases Nat.eq_zero_or_pos (a * d) with h | h
      · rw [h] at hCongr3
        have h1 := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp hCongr3
        have h2 := Nat.le_of_dvd Nat.one_pos h1
        omega
      · exact h
    have hdvd : c ∣ a * d - 1 := (Nat.modEq_iff_dvd' hDep2).mp hCongr3.symm
    set b := (a * d - 1) / c with hb
    have hcb : c * b = a * d - 1 := Nat.mul_div_cancel' hdvd
    have hbc : b < c := by
      by_contra h
      have h1 : c * c ≤ c * b := Nat.mul_le_mul_left c (Nat.le_of_not_lt h)
      have h2 : a * d < c * c := Nat.mul_lt_mul'' ha hd
      omega
    have hbAux11 : (b : ZMod p) = g 0 1 := by
      have h1 : ((c * b : ℕ) : ZMod p) = ((a * d - 1 : ℕ) : ZMod p) := by rw [hcb]
      push_cast [Nat.cast_sub hDep2] at h1
      rw [hcg, hPowAux4, htd] at h1
      have hDetAux4 := hg
      rw [Matrix.det_fin_two] at hDetAux4
      apply hc₀.mul_left_cancel
      rw [h1, ← hDetAux4]
      ring
    have hB7 : ((c * b : ℕ) : ℤ) = ((a * d - 1 : ℕ) : ℤ) := by rw [hcb]
    push_cast [Nat.cast_sub hDep2] at hB7
    beta_reduce
    rw [← hb, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · change Matrix.det !![(a : ℤ), (b : ℤ); (c : ℤ), (d : ℤ)] = 1
      rw [Matrix.det_fin_two_of]
      linarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hPowAux4, htd, hcg, hbAux11]
  · rintro ⟨c, a, d⟩ _ ⟨c', a', d'⟩ _ h
    have hAux2 := congrFun (congrFun h 1) 0
    have hZeroAux := congrFun (congrFun h 0) 0
    have hEleven := congrFun (congrFun h 1) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at hAux2 hZeroAux hEleven
    subst hAux2 hZeroAux hEleven
    rfl

end SL2LiftCounting
