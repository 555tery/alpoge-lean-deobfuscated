/- Reading edition
Unfolds successor recurrences for stage multipliers and level parameters, establishes
algebraic inequalities for positive-level estimates, and proves the positive-level norm
estimate bound across all positive stages.
-/

module
public import P.Roth.A.ArithmeticAuxiliaryDataRequirements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem multi_index_exponent_sequence_succ (N q d t u j : ℕ) :
    shiftedSlotDegree N q d t u (j + 1) = 4 * (degreeSeq N q d t u (j + 1) + importedOrder N q d t) + 2 + degreeIncrement N q d t u := rfl

theorem imported_kappa18_add_two (N q d t u j : ℕ) :
    degreeSeq N q d t u (j + 2) = degreeSeq N q d t u (j + 1) + importedOrder N q d t + (d - 1) *
        shiftedSlotDegree N q d t u (j + 1) := rfl

theorem imported_kappa17_cast_eq (N q d t u : ℕ) (hd : 1 ≤ d) :
    (degreeIncrement N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (relationDegree N q d t * ((2 * heightParam2 N q d t +
      1 / (2 * approxDenominator N q d t)) * approxDenominator N q d t + 2 * heightParam2 N q d t) + importedOrder N q d t * N)) := by
  have he : 0 < approxDenominator N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hDenomNeZero : (approxDenominator N q d t : ℝ) ≠ 0 := by positivity
  simp only [degreeIncrement]; push_cast; field_simp; ring

theorem multi_index_stage_weight_bound_succ (N q d t u j : ℕ) (h' : ℝ) :
    slotHeightSeq N q d t u h' (j + 1) = (d : ℝ) * (relationDegree N q d t * ((2 * heightParam2 N q d t + 1 /
        (2 * approxDenominator N q d t)) *
      approxDenominator N q d t + 2 * heightParam2 N q d t) + importedOrder N q d t * N) + (1 + 1 / (4 * d)) *
          h' * degreeSeq N q d t u (j + 2) :=
  rfl

theorem stage_weight_constant_nonneg (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem succ_mul_le_imported_kappa22 (N q d t u : ℕ) : (u + 1) * N ≤ totalSize N q d t u := by
  unfold totalSize
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem positive_level_weight_le_mul {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (hGammaNonneg6 : 0 ≤ γ) (hErrorSumNonneg : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (hOneLeScaledHeight : 1 ≤ N * (u + 1) * h') (hInvKLe : 1 / K ≤ h')
    (hHeightPos6 : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have hGNonneg : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have hGammaLeMul : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left hGammaNonneg6 hOneLeScaledHeight
  have hFactorLeTwo : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have hTermNonneg : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have hGMulLe : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX hGNonneg
  rw [e1]
  nlinarith [e2, hGammaLeMul, hFactorLeTwo, hTermNonneg, hGMulLe, hInvKLe]

theorem positive_level_norm_estimate : PositiveStageWeightGap := by
  intro N q d t u h' x J hN hd hParamBound hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hHeightPos6 : 0 < h' := by nlinarith
  have hOneLeScaledHeight : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ totalSize N q d t u := by exact_mod_cast succ_mul_le_imported_kappa22 N q d t u
  have hKappaPos : (0 : ℝ) < totalSize N q d t u := by nlinarith
  have hInvKLe : 1 / (totalSize N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ hKappaPos]; nlinarith [mul_le_mul_of_nonneg_left hK hHeightPos6.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ hParamBound]; exact hx
  have hKappaSucc : (degreeSeq N q d t u (j + 2) : ℝ) =
      degreeSeq N q d t u (j + 1) + importedOrder N q d t + ((d : ℝ) - 1) * shiftedSlotDegree N q d t u (j + 1) := by
    rw [imported_kappa18_add_two]; push_cast [Nat.cast_sub hd]; ring
  have hAuxEq : (shiftedSlotDegree N q d t u (j + 1) : ℝ) =
      4 * ((degreeSeq N q d t u (j + 1) : ℝ) + importedOrder N q d t) + 2 + degreeIncrement N q d t u := by
    rw [multi_index_exponent_sequence_succ]; push_cast; ring
  rw [imported_kappa17_cast_eq N q d t u hd] at hAuxEq
  refine ⟨?_, ?_⟩
  · rw [multi_index_stage_weight_bound_succ]
    exact add_nonneg (stage_weight_constant_nonneg _ _ _ _ _ _) (mul_nonneg (mul_nonneg (by positivity) hHeightPos6.le)
        (Nat.cast_nonneg _))
  · rw [multi_index_stage_weight_bound_succ, hKappaSucc]
    exact positive_level_weight_le_mul hd' (stage_weight_constant_nonneg _ _ _ _ _ _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hAuxEq.trans (by ring)) hOneLeScaledHeight hInvKLe hHeightPos6 hxJ

end ArithmeticCore.Roth2.Subspace2
