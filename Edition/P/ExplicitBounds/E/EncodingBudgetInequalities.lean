/- Reading edition
Collects arithmetic inequalities showing the encoding size dominates the parameters, the
auxiliary degree bound and the per-step and null-stage budgets needed in the algebraic
step.
-/

import P.ExplicitBounds.A.AlgebraicStepDefinitions

section

noncomputable section

namespace ArithBounds.AlgebraicStep


private theorem lt_renamingGroup_top {d : ℕ} (κ : ℕ) (hd : 1 ≤ d) : κ < ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) :=
  Nat.lt_of_lt_of_le κ.lt_succ_self (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

private theorem encode_eq_expanded (d r s l m κ : ℕ) :
    ArithmeticCore.HeightElimination.requiredDegree d r s l m κ =
      d * (100 * (r ^ 4 * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1))) + 100 * (r ^ 4 *
          ArithmeticCore.HeightElimination.degreeStepFactor d κ (d +
          1))) := by
  rw [ArithmeticCore.HeightElimination.requiredDegree]; ring

private theorem auxDegreeBound_le (r s l m : ℕ) :
    auxDegreeBound r s l m ≤ 36 * (r ^ 4 * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1))) :=
  calc auxDegreeBound r s l m = 36 * (r ^ 4 * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s))) :=
      by rw [auxDegreeBound]; ring
    _ ≤ 36 * (r ^ 4 * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1))) := by gcongr 36 * (_ * (_ * ?_)); omega

theorem encode_dominates_parameters (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    r ^ 2 < ArithmeticCore.HeightElimination.requiredDegree d r s l m κ ∧
        κ < ArithmeticCore.HeightElimination.requiredDegree d r s l m κ ∧ auxDegreeBound r s l m ≤
        ArithmeticCore.HeightElimination.requiredDegree d r s l m κ := by
  have hG := lt_renamingGroup_top κ hd
  have hRSqLe : r ^ 2 ≤ r ^ 4 * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hκ : κ < r ^ 4 * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) :=
    hG.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hA := encode_eq_expanded d r s l m κ ▸ Nat.le_mul_of_pos_left
    (100 * (r ^ 4 * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1))) + 100 * (r ^ 4 *
        ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1)))
        hd
  have hK := auxDegreeBound_le r s l m
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem step_budget_le_half_encode (d r s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : δ ≤ κ) :
    d * (auxDegreeBound r s l m + 2 * gapExponent r s l m + (r + 1) * δ) ≤ ArithmeticCore.HeightElimination.requiredDegree d r s l m
        κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hF : gapExponent r s l m ≤ r ^ 4 * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1)) :=
    calc gapExponent r s l m ≤ ArithmeticCore.HeightElimination.baseMultiplicity m * (r * (l + s + 1)) := by
          rw [gapExponent]; gcongr
          exact (Nat.sub_le _ _).trans (by gcongr <;> omega)
      _ = r * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1)) := by ring
      _ ≤ r ^ 4 * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1)) := by gcongr
  have hDeltaLe : (r + 1) * δ ≤ 2 * (r ^ 4 * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1)) :=
    calc (r + 1) * δ ≤ (2 * r ^ 4) * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) :=
          Nat.mul_le_mul (by omega) (hδ.trans (lt_renamingGroup_top κ hd).le)
      _ = 2 * (r ^ 4 * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1)) := by ring
  have hK := auxDegreeBound_le r s l m
  rw [encode_eq_expanded, show ∀ x y : ℕ, d * (100 * x + 100 * y) = 2 * (d * (50 * x + 50 * y)) by
    intros; ring, Nat.mul_div_cancel_left _ two_pos]
  exact Nat.mul_le_mul_left _ (by omega)

theorem null_budget_le_encode (d r s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (auxDegreeBound r s l m + ArithmeticCore.HeightElimination.baseMultiplicity m * (l - (2 * s + 1))) ≤
        ArithmeticCore.HeightElimination.requiredDegree d r s l m
        κ := by
  have hT : ArithmeticCore.HeightElimination.baseMultiplicity m * (l - (2 * s + 1)) ≤ r ^ 4 *
      (ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hK := auxDegreeBound_le r s l m
  rw [encode_eq_expanded]
  exact Nat.mul_le_mul_left _ (by omega)

end ArithBounds.AlgebraicStep
