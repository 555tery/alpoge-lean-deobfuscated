/- Reading edition
Proves nonnegativity of the field offset, brackets the house between consecutive powers of
q, and bounds log house differences, then derives log-height bounds for Bézout slot
coordinates.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount
    smallSlack ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3
    stageChoice hQIndep)

private theorem offset_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ rootDiscriminantScale F := by
  unfold rootDiscriminantScale; positivity

private theorem pow_exponent_le_house_lt_succ2 (hH : HouseAndLogNormLaws) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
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
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (to_exp_poly q x + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_house_sub_mul_log_le {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ} (hq : 1 ≤ q)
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
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hBound hq hDiv _ hQReal hz hMeasurable hDiff j a ha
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
    have hZero12 : extendedVariableWeights (s := s) n k τ u (hQBound8 j () 2) * (weightDenominator k * J) =
        (1 / 4 + smallSlack k) * J := by
      show (1 / 4 + smallSlack k) / (weightDenominator k : ℝ) * (weightDenominator k * J) = _
      field_simp
    rw [hden, hZero12]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ logHouse x := by
        rw [← Real.log_pow]
        simp only [ArithmeticCore.HeightElimination.logHouse]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (hxMem.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ hBound.le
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
      calc w (((q : 𝓞 F) ^ (hQIndep n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ rootDiscriminantScale F * w (x : F) := hDiff j w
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
      have hc := Nat.ceil_lt_add_one (div_nonneg hBound.le (mul_pos hr hLogQPos).le)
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
      have hsx : ‖e ((((q : 𝓞 F) ^ (hQIndep n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤ rootDiscriminantScale F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact hDiff j w
      have hProdEq : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (hQIndep n k q J + i + 1) - e ((((q : 𝓞 F) ^ (hQIndep n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have hNormProdLe : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (hQIndep n k q J + 1) * (3 * ‖e (x : F)‖) + rootDiscriminantScale F * ‖e (x : F)‖ := by
        rw [← norm_mul, hProdEq]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (hQIndep n k q J + i + 1) = (q : ℝ) ^ (hQIndep n k q J + 1) * (q : ℝ) ^ i := by ring
        have hPowNonneg : (0 : ℝ) ≤ (q : ℝ) ^ (hQIndep n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (hxMem.trans hbx) hPowNonneg
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (hQIndep n k q J + 1) * 3 + rootDiscriminantScale F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤ ((q : ℝ) ^ (hQIndep n k q J + 1) * 3 + rootDiscriminantScale F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have hOneLePow : (1 : ℝ) ≤ (q : ℝ) ^ (hQIndep n k q J + 1) := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous
