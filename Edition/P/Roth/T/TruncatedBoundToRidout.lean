/- Reading edition
Derives an S-adic Ridout type root approximation bound from truncated count bounds by
attaching factors x and y to a form and comparing logarithmic exponents.
-/

module
public import P.Roth.A.AugmentedHomogenizationProperties
public import P.Roth.P.PadicProductLogBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

theorem eval_form_eq_mul_xy (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    evalBinary (augmentedHomogenization d f) x y = evalBinary (homogenize5 d f) x y * x * y := by
  simp [augmentedHomogenization, evalBinary]

theorem rpow_lt_of_log_mul_lt2 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem exponent_inequality_assembly {d ε a h lx lF lA2 linearTerm off σ K N : ℝ} (hd : 2 ≤ d) (hLeOne : ε ≤ 1) (hDegAux : a ≤ h)
    (hxh : lx ≤ h) (hSB : (d + 2 - (2 + 2 / 3 * ε) - 2 * (ε / 12)) * h < off + N * σ)
    (hoff : off ≤ lF + lx + a + linearTerm) (hF : lF ≤ d * a + K + lA2) (hK : K + N * σ ≤ ε * a / 6) :
    a * (-2 - ε) < lA2 + linearTerm := by
  have h5 : 0 ≤ (d - 1 - 5 / 6 * ε) * (h - a) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem simpleOrSqrt_approximationDepth (D t : ℕ) : SimpleOrSqrtKappa (chernoffDimensionParameter D t) D (2 + 2 / (3 * ((t : ℝ) + 1))) := by
  left
  set T : ℝ := (t : ℝ) + 1 with hT
  have hOneLeT : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hTPos : 0 < T := by linarith
  have hTwoDivPos : 0 < 2 / (3 * T) := by positivity
  set κ : ℝ := 2 + 2 / (3 * T) with hκ
  have hTwoLeKappa : 2 ≤ κ := by linarith
  have hKappaPos : 0 < κ := by linarith
  refine ⟨hTwoLeKappa, ?_⟩
  set s : ℝ := 1 / κ with hs
  have hseq : s = 3 * T / (6 * T + 2) := by
    rw [hs, hκ]
    field_simp
    ring
  have hs1 : s ≤ 1 := by rw [hseq, div_le_one (by positivity)]; linarith
  set M : ℝ := 3 * T * (3 * T + 2) with hM
  have hMPos : 0 < M := by positivity
  set q : ℝ := 4 * s * (1 - s) with hq
  have hqNonneg : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hqa : q * (1 + 1 / M) = 1 := by
    rw [hq, hseq, hM]
    field_simp
    ring
  have hqLeOne : q ≤ 1 := by
    have : 0 ≤ q * (1 / M) := mul_nonneg hqNonneg (by positivity)
    nlinarith
  have hBernoulli : 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) :=
    one_add_mul_le_pow (by have : 0 ≤ 1 / M := by positivity
                           linarith) _
  have h4 : (19 : ℝ) / 15 ≤ 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) := by
    have hc : ((4 * (t + 1) ^ 2 : ℕ) : ℝ) = 4 * T ^ 2 := by
      rw [hT]
      push_cast
      ring
    rw [hc, hM]
    have : (4 : ℝ) / 15 ≤ 4 * T ^ 2 * (1 / (3 * T * (3 * T + 2))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpow2 : 2 ≤ (1 + 1 / M) ^ (12 * (t + 1) ^ 2) := by
    have h12 : 12 * (t + 1) ^ 2 = 4 * (t + 1) ^ 2 * 3 := by ring
    rw [h12, pow_mul]
    have hPowLowerBound : (19 : ℝ) / 15 ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) := h4.trans hBernoulli
    calc (2 : ℝ) ≤ (19 / 15) ^ 3 := by norm_num
      _ ≤ ((1 + 1 / M) ^ (4 * (t + 1) ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) hPowLowerBound 3
  have hqm : q ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 := by
    have hqPowMulPow : q ^ (12 * (t + 1) ^ 2) * (1 + 1 / M) ^ (12 * (t + 1) ^ 2) = 1 := by
      rw [← mul_pow, hqa, one_pow]
    have hqPowNonneg : 0 ≤ q ^ (12 * (t + 1) ^ 2) := pow_nonneg hqNonneg _
    nlinarith
  have hdk : (D : ℝ) < 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D
  have hn : chernoffDimensionParameter D t = 12 * (t + 1) ^ 2 * (Nat.log 2 D + 1) + 2 := by
    unfold chernoffDimensionParameter
    ring
  have hpn : q ^ chernoffDimensionParameter D t ≤ (1 / 2) ^ (Nat.log 2 D + 1) :=
    calc q ^ chernoffDimensionParameter D t ≤ q ^ (12 * (t + 1) ^ 2 * (Nat.log 2 D + 1)) :=
          pow_le_pow_of_le_one hqNonneg hqLeOne (by omega)
      _ = (q ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 D + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 D + 1) := pow_le_pow_left₀ (pow_nonneg hqNonneg _) hqm _
  have hDqPowLeOne : (D : ℝ) * q ^ chernoffDimensionParameter D t ≤ 1 :=
    calc (D : ℝ) * q ^ chernoffDimensionParameter D t ≤ D * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg D)
      _ ≤ 2 ^ (Nat.log 2 D + 1) * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  have hKappaRelation : 4 * (κ - 1) = q * κ ^ 2 := by
    rw [hq, hs]
    field_simp
  calc (D : ℝ) * (4 * (κ - 1)) ^ chernoffDimensionParameter D t = (D * q ^ chernoffDimensionParameter D t) * κ ^ (2 * chernoffDimensionParameter D t) := by
        rw [hKappaRelation, mul_pow, ← pow_mul]; ring
    _ ≤ 1 * κ ^ (2 * chernoffDimensionParameter D t) := mul_le_mul_of_nonneg_right hDqPowLeOne (by positivity)
    _ = κ ^ (2 * chernoffDimensionParameter D t) := one_mul _

theorem truncated_bound_to_ridout_of (hF : AugmentedHomogenizationProperties) (hP : PadicProductLogBounds) : truncatedBoundToRidout := by
  intro C hC d t hd f hfd hirr α hα S hS x y hx hy hxy hApprox
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hX : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  have hTwoLeD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have htNonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hF0 : evalBinary (homogenize5 d f) x y ≠ 0 := eval_homogenize_ne_zero_of_irreducible hfd hd hirr x y hy.ne'
  obtain ⟨hG, hLc⟩ := hF d f hfd hd hirr
  have hOneLeCoeffNorm : 1 ≤ integerPolynomialCoeffL1 f := by
    rw [← padded_tensor_homogenize d f]
    apply one_le_padded_tensor_of_ne_zero2
    intro h
    apply hF0
    rw [h]
    simp [evalBinary]
  have hCoeffNormPos : 0 < integerPolynomialCoeffL1 f := by linarith
  have hLogCoeffNormNonneg : 0 ≤ Real.log (integerPolynomialCoeffL1 f) := Real.log_nonneg hOneLeCoeffNorm
  have hσ : 0 ≤ sumOfPrimeLogs S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hLeOne : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have hEpsMul : ε * ((t : ℝ) + 1) = 1 := by rw [hε]; field_simp
  have hκ : (2 : ℝ) / (3 * ((t : ℝ) + 1)) = 2 / 3 * ε := by rw [hε]; field_simp
  have hβ : 1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1) = ε / 12 := by
    rw [hε, show ((chernoffStepParameter t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold chernoffStepParameter; push_cast; ring]
    field_simp
  have hc0 : (0 : ℝ) ≤ (C (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t) : ℝ) := Nat.cast_nonneg _
  have hDepthNonneg : (0 : ℝ) ≤ (chernoffDimensionParameter (d + 2) t : ℝ) := Nat.cast_nonneg _
  have hT : (ridoutHeightBound C d t : ℝ) = ((d : ℝ) + 6) * ((C (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t) : ℝ) +
      8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (chernoffDimensionParameter (d + 2) t : ℝ) := by
    unfold ridoutHeightBound; push_cast; ring
  have hLogLeLogSum : 1 + Real.log (integerPolynomialCoeffL1 f) ≤ 1 + Real.log (integerPolynomialCoeffL1 f) + sumOfPrimeLogs S := by linarith
  have hConstLe : (C (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t) : ℝ) ≤ (ridoutHeightBound C d t : ℝ) := by
    have : 0 ≤ ((d : ℝ) + 6) * (8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (chernoffDimensionParameter (d + 2) t : ℝ) := by
      positivity
    rw [hT]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hc0]
  have hCoeffBound : (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (chernoffDimensionParameter (d + 2) t : ℝ)) *
      (1 + Real.log (integerPolynomialCoeffL1 f) + sumOfPrimeLogs S) ≤ ε * Real.log y := by
    have h1 : 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (chernoffDimensionParameter (d + 2) t : ℝ) ≤ ε * (ridoutHeightBound C d t : ℝ) := by
      rw [hT]
      have e : ε * (((d : ℝ) + 6) * ((C (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t) : ℝ) + 8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) +
          6 * ((t : ℝ) + 1) * (chernoffDimensionParameter (d + 2) t : ℝ)) = ((d : ℝ) + 6) * (C (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t) : ℝ) * ε +
          (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (chernoffDimensionParameter (d + 2) t : ℝ)) * (ε * ((t : ℝ) + 1)) := by ring
      rw [e, hEpsMul]
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 6) hc0) hε0.le
      linarith
    calc _ ≤ ε * (ridoutHeightBound C d t : ℝ) * (1 + Real.log (integerPolynomialCoeffL1 f) + sumOfPrimeLogs S) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ε * ((ridoutHeightBound C d t : ℝ) * (1 + Real.log (integerPolynomialCoeffL1 f) + sumOfPrimeLogs S)) := by ring
      _ ≤ ε * Real.log y := mul_le_mul_of_nonneg_left hApprox hε0.le
  have hLogCoeff : Real.log 2 + Real.log (integerPolynomialCoeffL1 f) < ε * Real.log y := by
    have hW : (1 : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (chernoffDimensionParameter (d + 2) t : ℝ) := by nlinarith
    have := mul_le_mul hW hLogLeLogSum (by linarith) (by linarith)
    nlinarith
  obtain ⟨hoff, hPlaceBound⟩ := hP S hS (evalBinary (homogenize5 d f) x y) x y hF0 hx hy.ne'
  have hNormProdPos : 0 < ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hPlaceBound
  have hLogProdLower : -(Real.log |(x : ℝ)| + Real.log y) ≤
      Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
    have := Real.log_le_log (by positivity) hPlaceBound
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hX.ne' (abs_pos.mpr hY.ne').ne',
      abs_of_pos hY] at this
    linarith
  have hEvalZero : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have hAbsAlphaLeCoeffNorm : |α| ≤ integerPolynomialCoeffL1 f := abs_root_le_coefficient_norm hfd (by omega) hfNe hOneLeCoeffNorm hEvalZero
  have hEvalBound := cast_eval_homogenize_eq_mul_eval_div (K := ℝ) hfd.le x y hY.ne'
  have hDistPos : 0 < |α - x / y| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hF0 ?_)
    have : ((evalBinary (homogenize5 d f) x y : ℤ) : ℝ) = 0 := by rw [hEvalBound, ← heq, hEvalZero, mul_zero]
    exact_mod_cast this
  apply rpow_lt_of_log_mul_lt2 hY (mul_pos hDistPos hNormProdPos)
  rw [Real.log_mul hDistPos.ne' hNormProdPos.ne']
  by_cases h1 : |α - x / y| ≤ 1
  ·
    have hDegAux : Real.log y ≤ Real.log (pairHeight x y) :=
      Real.log_le_log hY (le_max_of_le_right (le_abs_self _))
    have hxh : Real.log |(x : ℝ)| ≤ Real.log (pairHeight x y) := Real.log_le_log hX (le_max_left _ _)
    have hRidoutBound : (C (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t) : ℝ) * (1 + Real.log (binaryCoeffNorm (augmentedHomogenization d f))) ≤
        Real.log (pairHeight x y) := by
      rw [hLc]
      calc _ ≤ (ridoutHeightBound C d t : ℝ) * (1 + Real.log (integerPolynomialCoeffL1 f) + sumOfPrimeLogs S) :=
            mul_le_mul hConstLe hLogLeLogSum (by linarith) (by linarith)
        _ ≤ Real.log y := hApprox
        _ ≤ _ := hDegAux
    have hFormNe : evalBinary (augmentedHomogenization d f) x y ≠ 0 := by
      rw [eval_form_eq_mul_xy]; exact mul_ne_zero (mul_ne_zero hF0 hx) hy.ne'
    have h2n : 2 ≤ chernoffDimensionParameter (d + 2) t := Nat.le_add_left 2 _
    have hDepthProp : SimpleOrSqrtKappa (chernoffDimensionParameter (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) := simpleOrSqrt_approximationDepth (d + 2) t
    have hRidoutParams : SUnitSplitBound (chernoffDimensionParameter (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) (1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1))
        (C (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t)) (augmentedHomogenization d f) :=
      hC (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t) h2n (by omega) _ hDepthProp _ hG
    have hSB := hRidoutParams S hS x y hxy hFormNe hRidoutBound
    rw [eval_form_eq_mul_xy, hκ, hβ] at hSB
    push_cast at hSB
    have hrR : |(x : ℝ) / y| ≤ integerPolynomialCoeffL1 f + 1 := by
      have h := abs_add_le α ((x : ℝ) / y - α)
      rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
      linarith
    have hlip := abs_eval_sub_eval_le_mul_abs_sub hfd (by linarith : (1 : ℝ) ≤ integerPolynomialCoeffL1 f + 1) hrR (by linarith : |α| ≤ integerPolynomialCoeffL1 f + 1)
    rw [hEvalZero, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
    have hAbsFormEvalLe : |((evalBinary (homogenize5 d f) x y : ℤ) : ℝ)| ≤
        (y : ℝ) ^ d * ((d : ℝ) * integerPolynomialCoeffL1 f * (integerPolynomialCoeffL1 f + 1) ^ d * |α - x / y|) := by
      rw [hEvalBound, abs_mul, abs_pow, abs_of_pos hY]
      exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le d)
    have hDPos : (0 : ℝ) < d := by linarith
    have p1 : (0 : ℝ) < (y : ℝ) ^ d := pow_pos hY d
    have p2 : (0 : ℝ) < (d : ℝ) * integerPolynomialCoeffL1 f := mul_pos hDPos hCoeffNormPos
    have hCoeffPowPos : (0 : ℝ) < (integerPolynomialCoeffL1 f + 1) ^ d := pow_pos (by linarith) d
    have hLogFormUpper : Real.log |((evalBinary (homogenize5 d f) x y : ℤ) : ℝ)| ≤ (d : ℝ) * Real.log y +
        (Real.log d + Real.log (integerPolynomialCoeffL1 f) + (d : ℝ) * Real.log (integerPolynomialCoeffL1 f + 1)) + Real.log |α - x / y| := by
      have := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hF0)) hAbsFormEvalLe
      rw [Real.log_mul p1.ne' (mul_pos (mul_pos p2 hCoeffPowPos) hDistPos).ne', Real.log_mul (mul_pos p2 hCoeffPowPos).ne' hDistPos.ne',
        Real.log_mul p2.ne' hCoeffPowPos.ne', Real.log_mul hDPos.ne' hCoeffNormPos.ne', Real.log_pow, Real.log_pow] at this
      linarith
    have hN : (((chernoffDimensionParameter (d + 2) t - 1 : ℕ) : ℕ) : ℝ) ≤ (chernoffDimensionParameter (d + 2) t : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hLogTermsBound : Real.log d + Real.log (integerPolynomialCoeffL1 f) + (d : ℝ) * Real.log (integerPolynomialCoeffL1 f + 1) +
        (((chernoffDimensionParameter (d + 2) t - 1 : ℕ) : ℕ) : ℝ) * sumOfPrimeLogs S ≤ ε * Real.log y / 6 := by
      have e1 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hDPos
      have e2 : Real.log (integerPolynomialCoeffL1 f + 1) ≤ 1 + Real.log (integerPolynomialCoeffL1 f) := by
        have := Real.log_le_log (by linarith) (show integerPolynomialCoeffL1 f + 1 ≤ 2 * integerPolynomialCoeffL1 f by linarith)
        rw [Real.log_mul two_ne_zero hCoeffNormPos.ne'] at this
        linarith
      have hDLogLe : (d : ℝ) * Real.log (integerPolynomialCoeffL1 f + 1) ≤ d * (1 + Real.log (integerPolynomialCoeffL1 f)) :=
        mul_le_mul_of_nonneg_left e2 hDPos.le
      have hTwelveDLe : 12 * (d : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) := by
        linarith [sq_nonneg (d : ℝ), hDPos]
      have hLogCoeffNonneg : 0 ≤ (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) - 6 * ((d : ℝ) + 1)) * Real.log (integerPolynomialCoeffL1 f) :=
        mul_nonneg (by linarith [sq_nonneg (d : ℝ), hDPos]) hLogCoeffNormNonneg
      have hLogSumTermNonneg : 0 ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) * sumOfPrimeLogs S := by positivity
      have hDepthLogNonneg : 0 ≤ (chernoffDimensionParameter (d + 2) t : ℝ) * Real.log (integerPolynomialCoeffL1 f) := mul_nonneg hDepthNonneg hLogCoeffNormNonneg
      have hMulLe := mul_le_mul_of_nonneg_right hN hσ
      linarith
    rw [abs_of_pos hY] at hoff
    exact exponent_inequality_assembly hTwoLeD hLeOne hDegAux hxh hSB hoff hLogFormUpper hLogTermsBound
  ·
    push_neg at h1
    have hLogDistPos : 0 < Real.log |α - x / y| := Real.log_pos h1
    have hLogDistLower : -(Real.log 2 + Real.log (integerPolynomialCoeffL1 f)) - 2 * Real.log y ≤
        Real.log |α - x / y| + Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      by_cases h2 : |(x : ℝ)| ≤ 2 * integerPolynomialCoeffL1 f * y
      · have := Real.log_le_log hX h2
        rw [Real.log_mul (by positivity) hY.ne', Real.log_mul two_ne_zero hCoeffNormPos.ne'] at this
        linarith
      · push_neg at h2
        have habs : |(x : ℝ) / y| - |α| ≤ |α - x / y| := by
          rw [abs_sub_comm α]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_div, abs_of_pos hY] at habs
        have hL2 : integerPolynomialCoeffL1 f ≤ |(x : ℝ)| / (2 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : |(x : ℝ)| / y - |(x : ℝ)| / (2 * y) = |(x : ℝ)| / (2 * y) := by field_simp; ring
        have hDistLower : |(x : ℝ)| / (2 * y) ≤ |α - x / y| := by linarith
        have := Real.log_le_log (by positivity) hDistLower
        rw [Real.log_div hX.ne' (by positivity), Real.log_mul two_ne_zero hY.ne'] at this
        linarith
    linarith


theorem truncated_bound_to_ridout : truncatedBoundToRidout := truncated_bound_to_ridout_of augmented_homogenization_properties padic_product_log_bounds

end ArithmeticCore.Roth2
