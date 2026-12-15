/- Reading edition
Bounds the logarithmic house of base and homogenizing coordinates, using positivity of the
scale constant and ceiling estimates that compare the level count times log q with J.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (stageCount smallSlack weightDenominator ackermannBound2 baseWeight3 hQIndep)

private theorem scale_const_pos {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < stageCount n k := by
  unfold stageCount
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem base_weight_mul_denominator_eq {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    baseWeight3 n k * (weightDenominator k * J) = (1 / (stageCount n k : ℝ) + smallSlack k) * J := by
  have hs : (weightDenominator k : ℝ) ≠ 0 := by
    unfold weightDenominator
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold baseWeight3
  field_simp

private theorem div_scale_le_level_count_mul_log {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (stageCount n k : ℝ) ≤ hQIndep n k q J * Real.log q := by
  have hr := scale_const_pos (n := n) hk
  have h := Nat.le_ceil (J / ((stageCount n k : ℝ) * Real.log q))
  unfold hQIndep
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem log_level_count_mul_log_le {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (hIndexJ : 0 < J)
    (hq : Real.log q ≤ smallSlack k * J) : hQIndep n k q J * Real.log q ≤ (1 / (stageCount n k : ℝ) + smallSlack k) * J := by
  have hr := scale_const_pos (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg hIndexJ.le (mul_pos hr hL).le)
  unfold hQIndep
  have e : J / ((stageCount n k : ℝ) * Real.log q) * Real.log q = 1 / (stageCount n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem log_house_one11 {F : Type} [Field F] [NumberField F] : logHouse (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [logHouse, h]

theorem base_and_homogenizing_coord_bounds : baseAndHomogenizingCoordinateBounds := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c hIndexJ hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := scale_const_pos (n := n) hk
  have hBoundA := log_level_count_mul_log_le (n := n) hk hL hIndexJ hq
  have hBoundJ := div_scale_le_level_count_mul_log (n := n) hk hL J
  have hWeightNonneg : (0 : ℝ) ≤ weightDenominator k * J := by positivity
  have hT := base_weight_mul_denominator_eq (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (hQIndep n k q J * ackermannBound2 n k τ l : ℕ) * Real.log q ≤ (ackermannBound2 n k τ l * baseWeight3 n k) * (weightDenominator k * J)
    push_cast
    rw [mul_assoc (ackermannBound2 n k τ l : ℝ) (baseWeight3 n k), hT]
    have : (0 : ℝ) ≤ ackermannBound2 n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (logHouse (z l) - ((hQIndep n k q J * ackermannBound2 n k τ l : ℕ) : ℝ) * Real.log q) ≤ weightDenominator k * J
    have hCeil : (stageCount n k : ℝ) * τ l ≤ ackermannBound2 n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ ackermannBound2 n k τ l * (J / (stageCount n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (ackermannBound2 n k τ l : ℝ) * (J / (stageCount n k : ℝ)) ≤ ackermannBound2 n k τ l * (hQIndep n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left hBoundJ (Nat.cast_nonneg _)
    have hneg : logHouse (z l) - ((hQIndep n k q J * ackermannBound2 n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (logHouse (z l) - ((hQIndep n k q J * ackermannBound2 n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (hQIndep n k q J : ℝ) * Real.log q ≤ baseWeight3 n k * (weightDenominator k * J)
    rw [hT]
    exact hBoundA
  · show (Q' : ℝ) * (logHouse (1 : 𝓞 F) - (hQIndep n k q J : ℝ) * Real.log q) ≤ weightDenominator k * J
    rw [log_house_one11]
    have : 0 ≤ (hQIndep n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (hQIndep n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous
