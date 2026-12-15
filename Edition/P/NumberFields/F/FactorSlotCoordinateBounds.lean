/- Reading edition
Brackets the house between consecutive powers of a prime, computes the log house of q^i as
i·log q, and evaluates weighted degree of variables, deriving factor slot coordinate
bounds.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirements

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (hQBound8 smallSlack ackermannBound2 weightDenominator baseWeight3
    variableWeights hQIndep stageCount weightedDegree2)

private lemma pow_exponent_le_house_lt_succ (hH : HouseAndLogNormLaws) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ to_exp_poly q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (to_exp_poly q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold to_exp_poly
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_house_nat_pow (hH : HouseAndLogNormLaws) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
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
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJNonneg hq hη hQ hz hu j a ha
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
  · simp only [extendedDenominatorExponent, extendedVariableWeights, variableWeights, extendedNumerator,
      hQBound8, selectedVariableFamily, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (weightDenominator k : ℝ)) * (weightDenominator k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (logHouse (z (u j)) - to_exp_poly q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ weightDenominator k * J := hQ
  · simp only [extendedDenominatorExponent, extendedVariableWeights, variableWeights, extendedNumerator,
      hQBound8, selectedVariableFamily, Matrix.cons_val_one, Matrix.cons_val_zero, weighted_degree_X4]
    have hR : (0 : ℝ) < stageCount n k := by simp only [stageCount]; push_cast; positivity
    have hDivLeLevelCount : J / (stageCount n k * Real.log q) ≤ hQIndep n k q J := Nat.le_ceil _
    have hLevelCountLt : (hQIndep n k q J : ℝ) < J / (stageCount n k * Real.log q) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hScaledTauLeCeil : (stageCount n k : ℝ) * τ (u j) ≤ ackermannBound2 n k τ (u j) := Nat.le_ceil _
    have hDivMulLogEq : J / (stageCount n k * Real.log q) * Real.log q = J / stageCount n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (ackermannBound2 n k τ (u j) : ℝ) * baseWeight3 n k * (weightDenominator k * J) =
          ackermannBound2 n k τ (u j) * (J / stageCount n k + smallSlack k * J) := by
        unfold baseWeight3; field_simp
      have hb : (hQIndep n k q J : ℝ) * Real.log q ≤ J / stageCount n k + smallSlack k * J := by
        have := mul_lt_mul_of_pos_right hLevelCountLt hlq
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
        exact mul_le_mul hScaledTauLeCeil h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (to_exp_poly q (z (u j)) : ℝ) * Real.log q - ((hQIndep n k q J * ackermannBound2 n k τ (u j) :
          ℕ) : ℝ) * Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((to_exp_poly q (z (u j)) : ℝ) * Real.log q - ((hQIndep n k q J * ackermannBound2 n k τ (u j) :
          ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ weightDenominator k * J := by positivity

end ArithmeticCore.NumberFields.PositivelyHomogeneous
