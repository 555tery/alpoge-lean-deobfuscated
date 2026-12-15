/- Reading edition
Uses logarithmic estimates and prime power bounds for algebraic integer houses to control
scaling exponents and residual logarithmic heights of extended variables.
-/

import P.NumberFields.W.WeightedHomogenizationArithmeticBounds

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open NumberField Module
open ArithmeticCore.E.PositivelyHomogeneous (hSecondCoord weightDenominator smallSlack)

namespace PrimeLogBounds

theorem log_le_log_add_div_sub_one (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem mul_log_le_sub_of_four_mul_sq_le (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have hXPos10 : 0 < X := by nlinarith
  have h1 := log_le_log_add_div_sub_one X (2 * a) hXPos10 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem div_ten_mul_log_prime_le (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have hXPos10 : 0 < X := by nlinarith
  have hqPos2 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log hqPos2 hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := mul_log_le_sub_of_four_mul_sq_le a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem log_three_add_offset_le (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ logRootDiscriminant F) :
    Real.log (3 + rootDiscriminantScale F) ≤ 4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + rootDiscriminantScale F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := by
    unfold rootDiscriminantScale
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have hLogFinrankNonneg : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + rootDiscriminantScale F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) :=
        Real.log_le_log (by unfold rootDiscriminantScale; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by linarith

end PrimeLogBounds

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

section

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
    have hErrorBound4 : (stageCount n k : ℝ) * τ l ≤ ackermannBound2 n k τ l := Nat.le_ceil _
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

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (hQBound8 smallSlack ackermannBound2 weightDenominator baseWeight3 variableWeights hQIndep stageCount weightedDegree2)

private lemma pow_exponent_le_house_lt_succ (hH : HouseAndLogNormLaws) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ to_exp_poly q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (to_exp_poly q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold to_exp_poly
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_house_nat_pow (hH : HouseAndLogNormLaws) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) (i : ℕ) :
    logHouse ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [logHouse, hh, max_eq_right h1, Real.log_pow]

private lemma weighted_degree_X4 {ι : Type} (w : ι → ℕ) (l : ι) : weightedDegree2 w (X l : MvPolynomial ι ℤ) = w l := by
  simp [weightedDegree2, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem factor_slot_coordinate_bounds : factorSlotCoordinateBounds := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hIndexJ hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < weightDenominator k := by simp only [weightDenominator]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := pow_exponent_le_house_lt_succ hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have hLogHouseEq : logHouse (z (u j)) = Real.log (house (z (u j) : F)) := by rw [logHouse, max_eq_right h1]
  have hLevelMulLogLe : (to_exp_poly q (z (u j)) : ℝ) * Real.log q ≤ logHouse (z (u j)) := by
    rw [hLogHouseEq, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : logHouse (z (u j)) - to_exp_poly q (z (u j)) * Real.log q < Real.log q := by
    rw [hLogHouseEq]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨tauValue, hTauNonneg, hTauBound⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [extendedDenominatorExponent, extendedVariableWeights, variableWeights, extendedNumerator, hQBound8, selectedVariableFamily, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (weightDenominator k : ℝ)) * (weightDenominator k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (logHouse (z (u j)) - to_exp_poly q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ weightDenominator k * J := hQ
  · simp only [extendedDenominatorExponent, extendedVariableWeights, variableWeights, extendedNumerator, hQBound8, selectedVariableFamily, Matrix.cons_val_one,
        Matrix.cons_val_zero, weighted_degree_X4]
    have hR : (0 : ℝ) < stageCount n k := by simp only [stageCount]; push_cast; positivity
    have hDivLeLevelCount : J / (stageCount n k * Real.log q) ≤ hQIndep n k q J := Nat.le_ceil _
    have hLogLevelCountLt : (hQIndep n k q J : ℝ) < J / (stageCount n k * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
    have hErrorBound4 : (stageCount n k : ℝ) * τ (u j) ≤ ackermannBound2 n k τ (u j) := Nat.le_ceil _
    have hDivMulLogEq : J / (stageCount n k * Real.log q) * Real.log q = J / stageCount n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (ackermannBound2 n k τ (u j) : ℝ) * baseWeight3 n k * (weightDenominator k * J) =
          ackermannBound2 n k τ (u j) * (J / stageCount n k + smallSlack k * J) := by
        unfold baseWeight3; field_simp
      have hb : (hQIndep n k q J : ℝ) * Real.log q ≤ J / stageCount n k + smallSlack k * J := by
        have := mul_lt_mul_of_pos_right hLogLevelCountLt hlq
        rw [add_mul, hDivMulLogEq, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (hQIndep n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [log_house_nat_pow hH hq.one_lt.le]
      have hTauMulJLe : τ (u j) * J ≤ ackermannBound2 n k τ (u j) * (hQIndep n k q J * Real.log q) := by
        have h3 : J / stageCount n k ≤ hQIndep n k q J * Real.log q := by
          rw [← hDivMulLogEq]; exact mul_le_mul_of_nonneg_right hDivLeLevelCount hlq.le
        have h4 : τ (u j) * J = (stageCount n k * τ (u j)) * (J / stageCount n k) := by field_simp
        rw [h4]
        exact mul_le_mul hErrorBound4 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (to_exp_poly q (z (u j)) : ℝ) * Real.log q - ((hQIndep n k q J * ackermannBound2 n k τ (u j) : ℕ) : ℝ) *
          Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((to_exp_poly q (z (u j)) : ℝ) * Real.log
            q - ((hQIndep n k q J * ackermannBound2 n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ weightDenominator k * J := by positivity

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount smallSlack ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice2 hQIndep)

private theorem offset_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ rootDiscriminantScale F := by
  unfold rootDiscriminantScale; positivity

private theorem pow_exponent_le_house_lt_succ2 (hH : HouseAndLogNormLaws) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ to_exp_poly q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (to_exp_poly q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ to_exp_poly q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (to_exp_poly q x + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_house_sub_mul_log_le {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ}
    (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : logHouse y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [ArithmeticCore.HeightElimination.logHouse]
  linarith

private theorem nat_mul_le_of_le_of_mul_le {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem bezout_slot_coordinate_bounds : bezoutSlotCoordinateBounds := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hIndexJ hq hDiv _ hQReal hz hMeasurable hDiff j a ha
  set x := z (u j)
  set i := to_exp_poly q x
  have hx : x ≠ 0 := (hMeasurable j).1
  have hk : (0 : ℝ) < weightDenominator k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold weightDenominator; push_cast; positivity
  have hLogQPos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := offset_nonneg F
  have hB : (1 : ℝ) ≤ 3 + rootDiscriminantScale F := by linarith
  obtain ⟨hxMem, hxBound⟩ := pow_exponent_le_house_lt_succ2 hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (extendedDenominatorExponent (s := s) n k q J τ z u (hQBound8 j () 2) : ℝ) = i + 1 := by
      show ((to_exp_poly q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have hZero12 : extendedVariableWeights (s := s) n k τ u (hQBound8 j () 2) * (weightDenominator k * J) = (1 / 4 + smallSlack k) * J := by
      show (1 / 4 + smallSlack k) / (weightDenominator k : ℝ) * (weightDenominator k * J) = _
      field_simp
    rw [hden, hZero12]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ logHouse x := by
        rw [← Real.log_pow]
        simp only [ArithmeticCore.HeightElimination.logHouse]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (hxMem.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ hIndexJ.le
      nlinarith
    · refine nat_mul_le_of_le_of_mul_le ?_ hQReal
      have hnum : extendedNumerator (s := s) n k q J z u c (hQBound8 j () 2) =
          (q : 𝓞 F) ^ (hQIndep n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_house_sub_mul_log_le hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (hQIndep n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (hQIndep n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ rootDiscriminantScale F * w (x : F) :=
            hDiff j w
        _ ≤ rootDiscriminantScale F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ rootDiscriminantScale F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left hxBound.le hr0
        _ ≤ (3 + rootDiscriminantScale F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (extendedDenominatorExponent (s := s) n k q J τ z u (hQBound8 j () 3) : ℝ) = hQIndep n k q J + 1 := by
      show ((hQIndep n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have hZero12 : extendedVariableWeights (s := s) n k τ u (hQBound8 j () 3) * (weightDenominator k * J) =
        (1 / (stageCount n k : ℝ) + 2 * smallSlack k) * J := by
      show (1 / (stageCount n k : ℝ) + 2 * smallSlack k) / (weightDenominator k : ℝ) * (weightDenominator k * J) = _
      field_simp
    rw [hden, hZero12]
    constructor
    · have hr : (0 : ℝ) < stageCount n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold stageCount; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg hIndexJ.le (mul_pos hr hLogQPos).le)
      have h1 : (hQIndep n k q J : ℝ) * Real.log q < J / stageCount n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc hLogQPos
        have h3 : J / ((stageCount n k : ℝ) * Real.log q) * Real.log q = J / stageCount n k := by
          field_simp
        unfold hQIndep; nlinarith
      have h4 : J / (stageCount n k : ℝ) = 1 / stageCount n k * J := by ring
      nlinarith
    · refine nat_mul_le_of_le_of_mul_le ?_ hQReal
      have hnum : extendedNumerator (s := s) n k q J z u c (hQBound8 j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((hQIndep n k q J : ℝ) + 1) = ((hQIndep n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_house_sub_mul_log_le hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (hMeasurable j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (hQIndep n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤
          rootDiscriminantScale F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact hDiff j w
      have auxiliaryBlockCompatibility : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (hQIndep n k q J + i + 1) - e
              ((((q : 𝓞 F) ^ (hQIndep n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have hNormProdLe : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (hQIndep n k q J + 1) * (3 * ‖e (x : F)‖) + rootDiscriminantScale F * ‖e (x : F)‖ := by
        rw [← norm_mul, auxiliaryBlockCompatibility]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (hQIndep n k q J + i + 1) =
            (q : ℝ) ^ (hQIndep n k q J + 1) * (q : ℝ) ^ i := by ring
        have hqPos2 : (0 : ℝ) ≤ (q : ℝ) ^ (hQIndep n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (hxMem.trans hbx) hqPos2
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (hQIndep n k q J + 1) * 3 + rootDiscriminantScale F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
            ((q : ℝ) ^ (hQIndep n k q J + 1) * 3 + rootDiscriminantScale F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have hqLower : (1 : ℝ) ≤ (q : ℝ) ^ (hQIndep n k q J + 1) :=
          one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end
