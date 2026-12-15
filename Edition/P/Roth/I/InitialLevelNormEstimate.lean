/- Reading edition
Combines a volume inequality with two auxiliary weighted estimates to bound a scaled
multiple of the level parameter, giving the initial stage norm estimate.
-/

module
public import P.Roth.A.ArithmeticAuxiliaryDataRequirements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem initial_level_linear_combination_bound {N q d t : ℕ} {S E psiCoeff radius6 x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d) (hIndexJ : 0 < J)
    (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * heightParam2 N q d t * approxDenominator N q d t + heightParam2 N q d t) -
        exponentScale N q t * S - d * N * logOffset2 N q - d) * J ≤ psiCoeff)
    (hu : exponentScale N q t * E - exponentScale N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * logOffset2 N q * J ≤ radius6)
    (hx : psiCoeff + radius6 ≤ x) :
    ((d : ℝ) * (2 * heightParam2 N q d t * approxDenominator N q d t + heightParam2 N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (exponentScale N q t : ℝ) = 16 * N * logOffset2 N q * ((t : ℝ) + 1) := by
    simp only [exponentScale]; push_cast; ring
  have hOneLeKappa : (1 : ℝ) ≤ logOffset2 N q := by
    have : 0 < logOffset2 N q := by unfold logOffset2; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (exponentScale N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ exponentScale N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (exponentScale N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * logOffset2 N q * d * J := by
    rw [hl]; field_simp
  have h3 : (exponentScale N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) = 4 * N * logOffset2 N q * d * J := by
    rw [hl]; field_simp; ring
  have hTwoLeNKappa : (2 : ℝ) ≤ N * logOffset2 N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * logOffset2 N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right hTwoLeNKappa (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

theorem initial_level_norm_estimate : InitialStageWeightGap := by
  intro N q d t u S E psiCoeff radius6 x J hN hd hIndexJ hvol hψ hu hx
  have hMain := initial_level_linear_combination_bound hN hd hIndexJ hvol hψ hu hx
  have hT : (1 : ℝ) ≤ relationDegree N q d t := by
    have : 0 < relationDegree N q d t := by unfold relationDegree; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ totalSize N q d t u := by
    have : 0 < totalSize N q d t u := by unfold totalSize; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * heightParam2 N q d t * approxDenominator N q d t + heightParam2 N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ hIndexJ]; exact hMain
  have hInvLeOne : 1 / (totalSize N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ relationDegree N q d t)
  refine ⟨by simp only [slotHeightSeq]; positivity, ?_⟩
  simp only [slotHeightSeq, shiftedSlotDegree]
  nlinarith [hm, hInvLeOne, hT]

end ArithmeticCore.Roth2.Subspace2
