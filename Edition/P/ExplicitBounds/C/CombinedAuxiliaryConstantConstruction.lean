/- Reading edition
Combines bounds parameterized by two functions with auxiliary, nonvanishing and
divisibility hypotheses to establish the required property of their composite constant.
-/

import P.Roth.G.GeneralPositionFrameCountingStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField

theorem combined_bound_of_aux_and_divisibility {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hS : UniformSubspaceBound A)
    (hP : GeneralPositionFrameInequality C) (hStepError3 : TruncatedCountingSumNonneg) (hNe :
        GeneralPositionFormsNonzero) (hDExists2 : listHeightAndLogBounds) :
    CubicBoundsWithThresholds (truncatedCountingBoundConstant A C) := by
  intro n q d t hn K _ _ hd L hgen x hx hUpper hPowLe
  obtain ⟨hLBound, hD0, _, hLr⟩ := hDExists2 K n q L ∅
  have hOneLeDelta : 1 ≤ hhNonneg2 L := by simp only [hhNonneg2]; linarith
  have hTNonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hCNonneg : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have hScaledCLeBound : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ truncatedCountingBoundConstant A C n q d t := by
    exact_mod_cast le_max_right _ _
  have haS : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ truncatedCountingBoundConstant A C n q d t := by
      exact_mod_cast le_max_left _ _
  push_cast at hScaledCLeBound
  have hOneLeBound : (1 : ℝ) ≤ truncatedCountingBoundConstant A C n q d t := by nlinarith
  have hpos : 0 ≤ (truncatedCountingBoundConstant A C n q d t : ℝ) * hhNonneg2 L := by positivity
  have hx0 : 0 ≤ absoluteLogProjectiveHeight x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hHeightEstimate := hStepError3 K n q L x
  by_cases hq : q ≤ n
  · have hQLeNReal : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t     : ℝ) + 1)) * absoluteLogProjectiveHeight x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg  (by linarith) hx0
    linarith
  push_neg at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hLLeBoundMulDelta : listHeight2 L ≤ (truncatedCountingBoundConstant A C n q d t : ℝ) * hhNonneg2 L := by
    have : listHeight2 L ≤ hhNonneg2 L := by simp only [hhNonneg2]; linarith
    nlinarith
  have hDotNeZero : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    hUpper (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans hLLeBoundMulDelta)
  obtain ⟨T, hTSpec, hTBound, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx hDotNeZero
  have hAMulDeltaLe : (A n q d (2 * t + 1) : ℝ) * hhNonneg2 L ≤ (truncatedCountingBoundConstant A C n q d t : ℝ) * hhNonneg2 L :=
    mul_le_mul_of_nonneg_right haS (by linarith)
  have hSmallHeightDotNeZero : ∀ y : Fin n → K, y ≠ 0 → absoluteLogProjectiveHeight y ≤ (A n q d (2 * t + 1) :
      ℝ) * hhNonneg2 L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => hUpper y hy (h.trans hAMulDeltaLe)
  have hAMulDeltaLtHeight : (A n q d (2 * t + 1) : ℝ) * hhNonneg2 L < absoluteLogProjectiveHeight x := lt_of_le_of_lt hAMulDeltaLe hPowLe
  have key := hS n q d (2 * t + 1) hn K hd L x hx hSmallHeightDotNeZero hAMulDeltaLtHeight T hTSpec hTBound hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have hScaledCLeHeight : (C n q : ℝ) * hhNonneg2 L * (2 * ((t : ℝ) + 1)) ≤ absoluteLogProjectiveHeight x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * hhNonneg2 L ≤ (truncatedCountingBoundConstant A C n q d t : ℝ) * hhNonneg2 L :=
      mul_le_mul_of_nonneg_right hScaledCLeBound (by linarith)
    nlinarith
  have hCMulDeltaLe : (C n q : ℝ) * hhNonneg2 L ≤ (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * absoluteLogProjectiveHeight x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact hScaledCLeHeight
  nlinarith

end ArithBounds.SubspaceTheorem2
