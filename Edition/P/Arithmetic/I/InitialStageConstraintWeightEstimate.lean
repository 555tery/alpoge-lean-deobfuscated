/- Reading edition
Combines a real inequality, a nonnegativity estimate, and the normalized maximum
constraint weight formula to establish the initial stage weight bound.
-/

import P.Arithmetic.S.SquarefreeFormStageWeightParameters

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open ArithmeticCore.HeightElimination

private theorem initial_stage_real_inequality {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h)
    (ho : 0 ≤ o)
    (hOLeH : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o)
    (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hR5 : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have hLLe : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have hSizeNonneg2 : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have hProdNonneg28 : 0 ≤ G := mul_nonneg hSizeNonneg2 (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hSizeNonneg2 hs)
      (div_nonneg (mul_nonneg hSizeNonneg2 (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN hProdNonneg28
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have hDivLe : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg hSizeNonneg2 (by linarith : (0:ℝ) ≤ q - 3))
        (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg hSizeNonneg2 hs]
  have hMain : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have hDivLeG : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg hProdNonneg28 ho]
  have hTLe : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have hTwelveLe : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hProdNonneg28) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have hEightLe : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith

private theorem weighted_difference_nonneg {K D g q h o A : ℝ} (hg : 0 ≤ g)
    (hKAux6 : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (hSumNonneg32 : 0 ≤ h + o) (hANonneg14 : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD hSumNonneg32]

private theorem normalized_weight_eq_div {q r : ℕ} {h o A J : ℝ} (w : Constraint r → ℝ) (hq : 2 ≤ q)
    (hr : 0 < r)
    (hIndexJ : 0 < J) (ho : 0 ≤ o) : binaryWeightBound q r (normalizedConstraintWeight q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : normalizedConstraintWeight q r h o A J w Constraint.denominatorVar = (h + o) / J := by simp [normalizedConstraintWeight]
  have e2 : normalizedConstraintWeight q r h o A J w Constraint.numeratorVar = (h + o) / J := by simp [normalizedConstraintWeight]
  have hExpEqPow2 : normalizedConstraintWeight q r h o A J w Constraint.beta = (q * h - A + o) / (r * J) := by simp [normalizedConstraintWeight]
  have hPenaltyBound : normalizedConstraintWeight q r h o A J w Constraint.middleVar = (A + o) / J := by simp [normalizedConstraintWeight]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) hIndexJ]
    nlinarith [mul_nonneg ho hIndexJ.le]
  rw [binaryWeightBound, e1, e2, hExpEqPow2, hPenaltyBound, max_eq_left hb, max_self]

theorem initial_stage_weight_bound : InitialStageWeightBound := by
  intro d q t s m κ h o A N w hd hq hh ho hOLeH hANonneg14 hA hN
  have hr0 : 0 < exponentR2 q t := by unfold exponentR2; positivity
  have hR5 : 2 ≤ exponentR2 q t := by unfold exponentR2; nlinarith
  have hSixLe : 6 * (s + 1) ≤ auxiliaryLength s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold auxiliaryLength; omega
  have hTwoSLe : 2 * s + 1 ≤ auxiliaryLength s q t := by omega
  have hExpLe : (s + 1) * exponentR2 q t ≤ (exponentR2 q t - 1) * auxiliaryLength s q t := by
    calc (s + 1) * exponentR2 q t ≤ auxiliaryLength s q t := by
          unfold exponentR2 auxiliaryLength
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (exponentR2 q t - 1) * auxiliaryLength s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ numeratorPower q m := by unfold numeratorPower; nlinarith
  have hk : 10 * (2 * numeratorPower q m + 9 * d * q) ≤ requiredInstanceSize s m κ d q t := by
    have hDQPos : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * numeratorPower q m ≤ requiredInstanceSize s m κ d q t := by
      unfold requiredInstanceSize annihilatingPolynomialDegreeBound
      calc 100 * d * q * numeratorPower q m = 100 * d * q * 1 * (numeratorPower q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul hDQPos (show 12 ≤ numeratorPower q m by omega)]
  set l := auxiliaryLength s q t with hl
  set T : ℝ := (baseMultiplicity m : ℝ) with hT
  set K' : ℝ := (numeratorPower q m : ℝ) with hK'
  have hTNegEight : 8 ≤ T := by rw [hT, baseMultiplicity]; push_cast; nlinarith
                                  [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (exponentR2 q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [exponentR2]; push_cast; ring
  have hReal : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by
    rw [hl, auxiliaryLength]; push_cast; ring
  have hG : (initialVanishingOrder s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [initialVanishingOrder, Nat.cast_mul, Nat.cast_sub hTwoSLe]; push_cast; ring
  have hg : (betaWeightDiscount (exponentR2 q t) s l m : ℝ) =
      T * ((exponentR2 q t - 1) * l - (s + 1) * exponentR2 q t) := by
    rw [betaWeightDiscount, Nat.cast_mul, Nat.cast_sub hExpLe, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ exponentR2 q t)]
    push_cast; ring
  have hK : (initialNumeratorDegree q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [initialNumeratorDegree, Nat.cast_mul, hG]
  have hD : (auxiliaryDegreeAllowance s l m : ℝ) = 2 * T * (l + s) := by rw [auxiliaryDegreeAllowance]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < exponentR2 q t := by exact_mod_cast hr0
  have hIndexJ : 0 < heightScale2 d q m h := by unfold heightScale2; positivity
  have hW := normalized_weight_eq_div (h := h) (A := A) w (by omega : 2 ≤ q) hr0 hIndexJ ho
  have hS : stageWeightBound d q (exponentR2 q t) s l m κ
      (normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h) w) 0 =
      d / heightScale2 d q m h * ((initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * (h + o)
        - betaWeightDiscount (exponentR2 q t) s l m / (exponentR2 q t : ℝ) * (q * h - A + o)) := by
    rw [stageWeightBound, hW]; simp only [normalizedConstraintWeight]; simp
    field_simp
  have hLLeFour : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast hSixLe
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hSizeNonneg2 : (0 : ℝ) ≤ T := by linarith
  have hProdNonneg28 : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg hSizeNonneg2 (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (betaWeightDiscount (exponentR2 q t) s l m : ℝ) / exponentR2 q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : betaWeightDiscount (exponentR2 q t) s l m ≤ baseMultiplicity m * (l * exponentR2 q t) := by
      unfold betaWeightDiscount
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
          (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (betaWeightDiscount (exponentR2 q t) s l m : ℝ) ≤ baseMultiplicity m * (l * exponentR2 q t) := by exact_mod_cast this
    rw [hT]; linarith
  have hQhNonneg : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((initialNumeratorDegree q s l m : ℝ) + auxiliaryDegreeAllowance s l m) * (h + o)
      - betaWeightDiscount (exponentR2 q t) s l m / (exponentR2 q t : ℝ) * (q * h - A + o) := by
    apply weighted_difference_nonneg (by positivity) _ (by positivity) (by positivity) hANonneg14
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl hQhNonneg
    have e2 := mul_le_mul_of_nonneg_right hLLeFour hSizeNonneg2
    have hExpEqPow2 := mul_le_mul_of_nonneg_right hP' (mul_nonneg hProdNonneg28 hh.le)
    have hPenaltyBound := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg hProdNonneg28 ho)
    have hMul := mul_le_mul_of_nonneg_right e2 hQhNonneg
    linarith only [e1, hExpEqPow2, hPenaltyBound, hMul]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have hCast : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ requiredInstanceSize s m κ d q t := by
    rw [hK']; exact_mod_cast hk
  have hInvLe : 1 / (requiredInstanceSize s m κ d q t : ℝ) ≤ d / heightScale2 d q m h * h := by
    rw [show (d : ℝ) / heightScale2 d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold heightScale2; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) hCast
  have hBound : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at hOLeH; linarith only [hOLeH, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := initial_stage_real_inequality (u := (t : ℝ) + 1) hTNegEight hq' hs0
      (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR hReal hP' hh ho hBound hA hN
  have hDivNonneg : 0 ≤ (d : ℝ) / heightScale2 d q m h := by positivity
  have hKey := mul_le_mul_of_nonneg_left key hDivNonneg
  rw [hS, hK, hD, hG, hg]
  calc _ ≤ (d : ℝ) / heightScale2 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((exponentR2 q t - 1) * l - (s + 1) * exponentR2 q t) / exponentR2 q t * (q * h - A + o)) +
          d / heightScale2 d q m h * h := by gcongr
    _ = (d : ℝ) / heightScale2 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((exponentR2 q t - 1) * l - (s + 1) * exponentR2 q t) / exponentR2 q t *
              (q * h - A + o) + h) := by ring
    _ ≤ _ := hKey
    _ = _ := by ring

end ArithmeticCore.SquarefreeHomogeneousForm
