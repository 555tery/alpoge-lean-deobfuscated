/- Reading edition
Combines coprime fraction reduction, logarithmic estimates, and admissible parameter
choices to convert binary form growth into explicit Roth-type approximation bounds.
-/

import P.Roth.R.RothParameterStatements
import P.ExplicitBounds.H.HomogenizedRootApproximationEstimates

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues MvPolynomial

theorem log_root_error_factor_le {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have hdPos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdOne2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLPos : 0 < L := by linarith
  have hLAddOnePos : 0 < L + 1 := by linarith
  have hLogNonneg33 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLogDLeSubOne : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hdPos
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hLogAddOneLe : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log hLAddOnePos h2
    rw [Real.log_mul two_ne_zero hLPos.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos hdPos hLPos).ne' (pow_ne_zero _ hLAddOnePos.ne'),
    Real.log_mul hdPos.ne' hLPos.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hLogAddOneLe hdPos.le, mul_le_mul_of_nonneg_right hdOne2 hLogNonneg33]

theorem exists_reduced_fraction_le_denominator (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, hReducedCoprime, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hReducedDenomPos : 0 < y' := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨x', y', hReducedDenomPos, ?_, Int.isCoprime_iff_gcd_eq_one.mpr hReducedCoprime, ?_⟩
  · nlinarith
  · have hgCastNeZero : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by     exact_mod_cast hReducedDenomPos.ne'
    rw [hx, hy']
    push_cast
    field_simp

theorem rpow_le_of_log_mul_le {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e ≤ Real.log B) :
    y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem rpow_lt_of_log_mul_lt {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem roth_bound_of_reduced_error_bound {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hReducedApproximation : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (univariateCoeffL1Norm f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) < |α - x /
            y|) :
    RothTypeApproximationBound d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy hyBound
  have hyPos2 : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y ≠ 0 :=
      WeightedRothBounds.eval_homogenize_binary_ne_zero hfd hd hirr x y hy.ne'
  have hNormOne2 : 1 ≤ univariateCoeffL1Norm f := by
    rw [← WeightedRothBounds.coeff_norm_homogenize_binary d f]
    apply WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero
    intro h
    apply hF0
    rw [h]
    simp [evalBinaryPoly]
  have hLogNonneg33 : 0 ≤ Real.log (univariateCoeffL1Norm f) := Real.log_nonneg hNormOne2
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set coeffLogFactor := 1 + Real.log (univariateCoeffL1Norm f) with hCoeffLogFactorDef
  have hOneLeFactor : 1 ≤ coeffLogFactor := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have hTOne : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have hEpsilonMulTEqOne : e * T = 1 := by
    rw [he]
    field_simp
  have hScaledFactorNonneg : 0 ≤ C * coeffLogFactor := mul_nonneg hC (by linarith)
  have hScaledFactorLeLogY : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * coeffLogFactor ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) hScaledFactorNonneg]
  have hFactorLeMulLogY : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * coeffLogFactor ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left hScaledFactorLeLogY he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * coeffLogFactor
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * coeffLogFactor) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * coeffLogFactor) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * coeffLogFactor * (e * T) by ring, hEpsilonMulTEqOne, mul_one]
      _ ≤ e * Real.log y := this
  have hLogYNonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have hKPos : 0 < (d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d := by
    have : (0 : ℝ) < univariateCoeffL1Norm f + 1 := by linarith
    have : (0 : ℝ) < univariateCoeffL1Norm f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have hLogRootFactorLe : Real.log ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) ≤ 2 * d * coeffLogFactor :=
    log_root_error_factor_le (by omega) hNormOne2
  obtain ⟨x', y', hReducedDenomPos, hReducedDenomLe, hReducedCoprime, heq⟩ := exists_reduced_fraction_le_denominator x hy
  have hyPrimePos : (0 : ℝ) < y' := by exact_mod_cast hReducedDenomPos
  have hOneLeYPrime : (1 : ℝ) ≤ y' := by exact_mod_cast hReducedDenomPos
  have hLogYPrimeLe : Real.log y' ≤ Real.log y := Real.log_le_log hyPrimePos (by exact_mod_cast hReducedDenomLe)
  have hLogYPrimeNonneg : 0 ≤ Real.log y' := Real.log_nonneg hOneLeYPrime
  rw [heq] at h1 ⊢
  by_cases hReducedBoundApplies : 3 ≤ d ∧ C * coeffLogFactor ≤ Real.log y'
  · have hR := hReducedApproximation hReducedBoundApplies.1 f hfd hirr α hα x' y' hReducedDenomPos hReducedCoprime
      h1 hReducedBoundApplies.2
    refine lt_of_le_of_lt ?_ hR
    have hRhsPos : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) := by
      positivity
    apply rpow_le_of_log_mul_le hyPos2 hRhsPos
    rw [Real.log_div (Real.rpow_pos_of_pos hyPrimePos _).ne' hKPos.ne', Real.log_rpow hyPrimePos]
    have hExponentRewrite : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [hExponentRewrite]
    have hK' : Real.log ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8) (by linarith : (0 :
          ℝ) ≤ coeffLogFactor)]
    linarith [mul_le_mul_of_nonneg_left hLogYPrimeLe (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := root_error_ge_reciprocal_degree_bound hfd hd hirr hα hReducedDenomPos h1
    refine lt_of_lt_of_le ?_ hL
    have hRhsPos : 0 < 1 / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply rpow_lt_of_log_mul_lt hyPos2 hRhsPos
    rw [one_div, Real.log_inv, Real.log_mul hKPos.ne' (pow_pos hyPrimePos d).ne', Real.log_pow]
    by_cases hDegreeAtLeastThree : 3 ≤ d
    · have hlt : Real.log y' < C * coeffLogFactor := by
        by_contra hc
        exact hReducedBoundApplies ⟨hDegreeAtLeastThree, not_lt.mp hc⟩
      have hdCastPos : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * coeffLogFactor) := mul_lt_mul_of_pos_left hlt hdCastPos
      have hB : (d : ℝ) * (C * coeffLogFactor) + 2 * d * coeffLogFactor ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have hFactorLeMulT : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left hTOne (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) hScaledFactorNonneg,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ coeffLogFactor)]
      have heLogYNonneg : 0 ≤ e * Real.log y := mul_nonneg he0.le hLogYNonneg
      linarith
    · have hDegreeEqTwo : d = 2 := by omega
      subst hDegreeEqTwo
      have hA : (((2 : ℕ) : ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at hFactorLeMulLogY hLogRootFactorLe hA ⊢
      linarith

theorem reduced_error_bound_of_binary_growth {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : CoprimeFormValueLogBoundFamily adm C)
    {d t : ℕ} (hK : adm (chernoffDimensionParameter d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d) (hirr : Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α -
        x / y| ≤ 1)
    (hY : (C (chernoffDimensionParameter d t) d (chernoffStepParameter t) : ℝ) * (1 + Real.log (univariateCoeffL1Norm f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) < |α - x / y|
        := by
  have hyPos2 : (0 : ℝ) < y := by exact_mod_cast hy
  have hOneLeTAddOne : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hDegreeAtLeastThree : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hRidoutReciprocalEq : 1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((chernoffStepParameter t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold chernoffStepParameter; push_cast; ring]
  have hReciprocalLeTwelfth : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hFractionLeFiveSixths2 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hBetaLeDegreeMinusKappa : 1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [hRidoutReciprocalEq]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [hRidoutReciprocalEq]
    field_simp
    ring
  have hn : 2 ≤ chernoffDimensionParameter d t := by
    unfold chernoffDimensionParameter
    omega
  have hF0 : evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y ≠ 0 :=
      WeightedRothBounds.eval_homogenize_binary_ne_zero hfd (by omega) hirr x y
      hy.ne'
  have hNormOne2 : 1 ≤ univariateCoeffL1Norm f := by
    rw [← WeightedRothBounds.coeff_norm_homogenize_binary d f]
    apply WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero
    intro h
    apply hF0
    rw [h]
    simp [evalBinaryPoly]
  have hM : (y : ℝ) ≤ binaryPointSupNorm x y := by
    unfold binaryPointSupNorm
    rw [abs_of_pos hyPos2]
    exact le_max_right _ _
  have hMp : 0 < binaryPointSupNorm x y := lt_of_lt_of_le hyPos2 hM
  have hRidoutHeightBound : (C (chernoffDimensionParameter d t) d (chernoffStepParameter t) : ℝ) * (1 +
      Real.log (binaryPolyCoeffL1Norm (WeightedRothBounds.homogenizeBinary
      d f))) ≤
      Real.log (binaryPointSupNorm x y) := by
    rw [WeightedRothBounds.coeff_norm_homogenize_binary]
    exact hY.trans (Real.log_le_log hyPos2 hM)
  have hBinaryGrowth := hC (chernoffDimensionParameter d t) d (chernoffStepParameter t) hn hd _ hK hBetaLeDegreeMinusKappa
      (WeightedRothBounds.homogenizeBinary d f)
    ⟨WeightedRothBounds.homogenize_binary_is_homogeneous hfd.le,
        WeightedRothBounds.homogenize_binary_squarefree_over_rat hfd hirr⟩ x y hxy hF0 hRidoutHeightBound
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1) with hEEq
  have hENonneg : 0 ≤ E := by
    rw [hEEq]
    linarith
  have hAbsEvalPos : (0 : ℝ) < |((evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have hMaxPowLtAbsValue : binaryPointSupNorm x y ^ E < |((evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log hAbsEvalPos]
    apply Real.exp_lt_exp.mpr
    linarith [hBinaryGrowth]
  have hDenomPowLtAbsValue : (y : ℝ) ^ E < |((evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow hyPos2.le hM hENonneg) hMaxPowLtAbsValue
  have hApproxEstimate := abs_homogenize_eval_le_root_error hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hyPos2, ← hsum, hEEq]
    congr 1
    ring
  have hdPos : (0 : ℝ) < d := by linarith
  have hKPos : 0 < (d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d := by
    have : (0 : ℝ) < univariateCoeffL1Norm f + 1 := by linarith
    have : (0 : ℝ) < univariateCoeffL1Norm f := by linarith
    positivity
  rw [div_lt_iff₀ hKPos]
  have hSplitPowLt : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le hDenomPowLtAbsValue hApproxEstimate
  have := lt_of_mul_lt_mul_left hSplitPowLt (pow_nonneg hyPos2.le d)
  linarith


theorem roth_kappa_simple_admissible {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : ThueSiegelAdmissibleChernoff
    (chernoffDimensionParameter d t) d (2 + 5 / (6 * ((t : ℝ) +
    1))) := by
  unfold ThueSiegelAdmissibleChernoff
  have hTOne : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have htAddOneNeZero : (t : ℝ) + 1 ≠ 0 := by linarith
  have hFractionPos : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have hFractionLeFiveSixths : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hFractionPos hFractionLeFiveSixths ⊢
  have hTwoAddDeltaNeZero : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have hOneSubXNonneg : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have hOneLeScaledX : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have hScaledXEq : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [hScaledXEq, le_div_iff₀ (by positivity)]
    nlinarith
  have hOneSubXLeExp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hExpNegOneLeHalf : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hExponentCast : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have hBlockDecay : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ hOneSubXNonneg hOneSubXLeExp _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [hExponentCast]; linarith)
      _ ≤ 1 / 2 := hExpNegOneLeHalf
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : chernoffDimensionParameter d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold chernoffDimensionParameter
    ring
  have hpn : (1 - x) ^ chernoffDimensionParameter d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ chernoffDimensionParameter d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one hOneSubXNonneg (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg hOneSubXNonneg _) hBlockDecay _
  have hdOne2 : (d : ℝ) * (1 - x) ^ chernoffDimensionParameter d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ chernoffDimensionParameter d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ chernoffDimensionParameter d t * (1 - x) ^ chernoffDimensionParameter d t)
      = ((2 + δ) ^ 2) ^ chernoffDimensionParameter d t * ((d : ℝ) * (1 - x) ^ chernoffDimensionParameter d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ chernoffDimensionParameter d t * 1 := mul_le_mul_of_nonneg_left hdOne2 (by positivity)
    _ = ((2 + δ) ^ 2) ^ chernoffDimensionParameter d t := mul_one _

theorem binary_growth_to_approximation : ChernoffImpliesRothApproximation := by
  intro C hC d t hd
  have h := roth_bound_of_reduced_error_bound (t := t) hd (C := (C (chernoffDimensionParameter d t) d
      (chernoffStepParameter t) : ℝ)) (Nat.cast_nonneg
      _)
    (fun hDegreeAtLeastThree _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      reduced_error_bound_of_binary_growth (adm := ThueSiegelAdmissibleChernoff) hC (roth_kappa_simple_admissible
          (by omega) t) hDegreeAtLeastThree hfd hirr hα hy hxy h1 hY)
  unfold rothConstantFromChernoff
  push_cast
  exact h

end ArithBounds.RothTheorem2
