/- Reading edition
Gives cancellation lemmas in an ordered valuation group, expresses the four-term maximum
valuation, extracts lower bounds from sums, and shows the pairwise combination attains the
maximum for maximal indices.
-/

import P.Arithmetic.D.DerivativeMinorValuationMaximum

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem le_of_mul_le_mul_left_ne_zero2 {a b c : Γ} (ha : a ≠ 0) (h : a * b ≤ a * c) : b ≤ c := by
  have := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a⁻¹)
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at this

theorem mul_lt_mul_left_ne_zero {a b c : Γ} (ha : a ≠ 0) (h : b < c) : a * b < a * c :=
  mul_lt_mul_of_pos_left h (zero_lt_iff.2 ha)

theorem mul_le_mul_left_val {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a)

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem maxValuation_eq_max_four (c : Fin 4 → F) : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_coord_valuation_eq_max v c
    rw [← hi]
    fin_cases i <;> simp
  · exact max_le (max_le (coord_valuation_le_max v c 0) (coord_valuation_le_max v c 1))
      (max_le (coord_valuation_le_max v c 2) (coord_valuation_le_max v c 3))

theorem le_val_left_of_add {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hy : v y < T) : T ≤ v x := by
  rcases le_max_iff.1 (h.trans (v.map_add x y)) with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 hy)

end


section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem le_val_right_of_add {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hx : v x < T) : T ≤ v y := by
  rw [add_comm] at h; exact le_val_left_of_add v h hx

theorem lt_of_mul_lt_mul_left_val {a b c : Γ} (h : a * b < a * c) : b < c :=
  not_le.1 fun h' => absurd h (not_lt.2 (mul_le_mul_left_val h'))

theorem wronsk_val_eq_max_of_maximal [CharZero F] {c : Fin 4 → F} (hNonzero : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hMapEq : ∀ i j, i ≠ j → derivativeBracket D c i j ≠ 0) (hR : ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock D v δ c)
        {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (hMJ : v (c j) = max (v (c 2)) (v (c 3))) :
    v (derivativeBracket D c i j) = maxMinorValuation D v c := by
  set E := maxMinorValuation D v c with hEEq
  set N := n746359 v c with hNSpec
  have hWitness : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (hNonzero k)
  have hle := coord_valuation_le_max v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness 0)) (hle 0))
  have hNBound : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (hMapEq 0 1 (by decide))))
    (minor_valuation_le_max D v c 0 1))
  have hMaxDef2 : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := maxValuation_eq_max_four v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (derivativeBracket D c 0 1) < v (c i) * E) ∧ v (c i) * v (derivativeBracket D c 2 3) < v (c j) * E ∧
      v (derivativeBracket D c 0 1) < E ∧ v (derivativeBracket D c 2 3) < E := by
    unfold ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · have hMEq5 : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ hNBound).1 (by simpa [ExistsOcticWithUniqueSingularRoot.e721402] using hem)
      have hMaxLast : max (v (c 2)) (v (c 3)) = N := by
        rw [hMaxDef2] at hMEq5 ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at hMEq5; exact absurd hMEq5 (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hMEq5) zero_le (by norm_num)
      obtain ⟨p2, hStep16⟩ := both_eq_max_of_octic_diff_lt v hN hMaxLast hbe
      have hp := hR.1
      simp only [ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor, ExistsOcticWithUniqueSingularRoot.e721402,
          f670928, ← hEEq, ← hNSpec] at hp
      have hp' : v (derivativeBracket D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos hNBound 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have hWeightBound : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have huZeroOne : v (derivativeBracket D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ hNBound).2 hMEq5.le))
      have h23 : N ^ 7 * v (derivativeBracket D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (weighted_minor_identity_of_octic D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (minor_valuation_le_max D v c _ _)
      have hAuxBound : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMEq5 zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, huZeroOne, ?_⟩
      · rw [hmi]
        calc v (c l) * v (derivativeBracket D c 0 1) ≤ N * v (derivativeBracket D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := mul_lt_mul_left_ne_zero hN hp'
          _ = _ := hWeightBound
      · rw [hmi, hMJ, hMaxLast]
        apply lt_of_mul_lt_mul_left_val (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (derivativeBracket D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (derivativeBracket D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := mul_le_mul_left_val h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := hAuxBound
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply lt_of_mul_lt_mul_left_val (a := N ^ 7)
        calc N ^ 7 * v (derivativeBracket D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMEq5 zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have hMax01 : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ hNBound).1 (not_lt.1 (by simpa [ExistsOcticWithUniqueSingularRoot.e721402] using hem)))
      have hA := coord_max_swap_pairs v c
      have hMax23Norm : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [ExistsOcticWithUniqueSingularRoot.e721402, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [swapPairs3] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [ExistsOcticWithUniqueSingularRoot.o097893, ExistsOcticWithUniqueSingularRoot.octicDifference] at hnb
        exact (div_lt_one₀ (pow_pos hNBound 8)).1 hnb
      obtain ⟨p0, p1⟩ := both_eq_max_of_octic_diff_lt v hN hMax01 hbe
      obtain ⟨p2, hStep16⟩ := both_eq_max_of_octic_diff_lt v hN hMax23Norm (by rw [e2]; exact hbe)
      simp only [o153732, f670928, ← hEEq, ← hNSpec] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos hNBound 2)).1 hnn
      have hComboLt : v (derivativeBracket D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have hBlock23Prod : v (derivativeBracket D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, hMax01]
      have hcj : v (c j) = N := by rw [hMJ, hMax23Norm]
      have imported_bound_spec : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, hComboLt, hBlock23Prod⟩
      · rw [imported_bound_spec l, hci]; exact mul_lt_mul_left_ne_zero hN hComboLt
      · rw [hci, hcj]; exact mul_lt_mul_left_ne_zero hN hBlock23Prod
  obtain ⟨hNeg, hSq2, hComboLt, hBlock23Prod⟩ := U
  have hEBound : ∀ k l, v (derivativeBracket D c k l) ≤ E := fun k l => minor_valuation_le_max D v c k l
  have hki : ∀ k, (k = 0 ∨ k = 1) → v (c k) ≤ v (c i) := fun k hk => by
    rw [hmi]; rcases hk with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hlj : ∀ l, (l = 2 ∨ l = 3) → v (c l) ≤ v (c j) := fun l hl => by
    rw [hMJ]; rcases hl with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have S1 : ∀ k l, (k = 0 ∨ k = 1) → v (derivativeBracket D c k l) = E → v (derivativeBracket D c i l) = E := by
    intro k l hk hCeil
    by_cases hki' : k = i
    · rw [← hki']; exact hCeil
    have hp : v (derivativeBracket D c k i) = v (derivativeBracket D c 0 1) := by
      rcases hk with rfl | rfl <;> rcases hi with rfl | rfl
      · exact absurd rfl hki'
      · rfl
      · exact valuation_derivative_minor_swap D v c 1 0
      · exact absurd rfl hki'
    have h1 : v (c i) * E ≤ v (c k * derivativeBracket D c i l + c l * derivativeBracket D c k i) := by
      rw [← derivative_minor_three_term_identity D c k l i, map_mul, hCeil]
    have h2 : v (c l * derivativeBracket D c k i) < v (c i) * E := by rw [map_mul, hp]; exact hNeg l
    have h3 := le_val_left_of_add v h1 h2
    rw [map_mul] at h3
    have h4 : v (c i) * E ≤ v (c i) * v (derivativeBracket D c i l) :=
      h3.trans (mul_le_mul_of_nonneg_right (hki k hk) zero_le)
    exact le_antisymm (hEBound _ _) (le_of_mul_le_mul_left_ne_zero2 (hWitness i) h4)
  have WeightedMaximum : ∀ l, (l = 2 ∨ l = 3) → v (derivativeBracket D c i l) = E → v (derivativeBracket D c i j) = E := by
    intro l hl hIL
    by_cases hRLe6 : l = j
    · rw [← hRLe6]; exact hIL
    have hp : v (derivativeBracket D c j l) = v (derivativeBracket D c 2 3) := by
      rcases hl with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hRLe6
      · exact valuation_derivative_minor_swap D v c 3 2
      · rfl
      · exact absurd rfl hRLe6
    have h1 : v (c j) * E ≤ v (c i * derivativeBracket D c j l + c l * derivativeBracket D c i j) := by
      rw [← derivative_minor_three_term_identity D c i l j, map_mul, hIL]
    have h2 : v (c i * derivativeBracket D c j l) < v (c j) * E := by rw [map_mul, hp]; exact hSq2
    have h3 := le_val_right_of_add v h1 h2
    rw [map_mul] at h3
    have h4 : v (c j) * E ≤ v (c j) * v (derivativeBracket D c i j) :=
      h3.trans (mul_le_mul_of_nonneg_right (hlj l hl) zero_le)
    exact le_antisymm (hEBound _ _) (le_of_mul_le_mul_left_ne_zero2 (hWitness j) h4)
  have key : ∀ k l, (k = 0 ∨ k = 1) → (l = 2 ∨ l = 3) → v (derivativeBracket D c k l) = E → v (derivativeBracket D c i j) = E :=
    fun k l hk hl h => WeightedMaximum l hl (S1 k l hk h)
  have hdiag : ∀ k, v (derivativeBracket D c k k) = 0 := fun k => by simp [derivativeBracket]
  obtain ⟨k, l, hCeil⟩ := exists_minor_valuation_eq_max D v c
  have hPowSplit : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have hLogBound4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp
  rcases hPowSplit with rfl | rfl | rfl | rfl <;> rcases hLogBound4 with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (hCeil.symm.trans (hdiag _)) hE
    | exact key _ _ (by decide) (by decide) hCeil
    | exact key _ _ (by decide) (by decide) ((valuation_derivative_minor_swap D v c _ _).symm.trans hCeil)
    | exact absurd hCeil (ne_of_lt hComboLt)
    | exact absurd hCeil (ne_of_lt hBlock23Prod)
    | exact absurd ((valuation_derivative_minor_swap D v c _ _).symm.trans hCeil) (ne_of_lt hComboLt)
    | exact absurd ((valuation_derivative_minor_swap D v c _ _).symm.trans hCeil) (ne_of_lt hBlock23Prod)

end
end ArithmeticCore.GaussNorm
