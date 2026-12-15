/- Reading edition
Splits the height threshold into explicit components and combines their inequalities to
bound sheared coefficients, integer parameters, coordinates and the numerator norm from
below where required.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications
import P.Arithmetic.P.PowerTwistHouseBound
import P.Arithmetic.L.LogHouseClosureProperties

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

namespace ShearedFormHeightAndNormBounds

theorem eval_zero_one_eq_top_coeff {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : evalBinaryForm G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [evalBinaryForm, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm hmCoeff
    have hDegSum : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hmCoeff
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

theorem log_abs_le_integer_log_height3 (s : ℤ) : Real.log |(s : ℝ)| ≤ integerLogHeight s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [integerLogHeight]
  · have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
    rw [integerLogHeight, max_eq_right this]

theorem integer_log_height_eq_log_abs_of_ne_zero5 {s : ℤ} (hs : s ≠ 0) : integerLogHeight s = Real.log |(s : ℝ)| := by
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  rw [integerLogHeight, max_eq_right this]

theorem height_threshold_decomposition (d q r : ℕ) : ∃ P M : ℝ,
    (factorizationConstant d q r : ℝ) = P + M + cubicDegreeBound2 d ∧
    2 * q * (d + q + 1) + q + 1 + 3 * (d + q + 1) + 1 ≤ P ∧
    (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤ P ∧
    (d : ℝ) ≤ M ∧ (d : ℝ) * r ≤ M ∧ (d : ℝ) * r ^ 4 ≤ M := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha : (1 : ℝ) ≤ q + 1 := by linarith
  have hb : (1 : ℝ) ≤ d + q + 2 := by linarith
  have hab : (0 : ℝ) ≤ (q + 1) ^ 3 * (d + q + 2) := by positivity
  have hSqLeCube : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h5 : (q + 1 : ℝ) ^ 3 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb hab
    nlinarith
  have h1 : 8 * (q : ℝ) ^ 2 + 1 ≤ 8 * (q + 1) ^ 2 := by nlinarith
  have h2 : 2 * (q : ℝ) * (d + q + 1) + q + 1 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have h3 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) ≤ 8 * (q + 1) ^ 2 * (2 * (q + 1) * (d + q + 2)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h7 : (q + 1 : ℝ) ^ 2 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) :=
    mul_le_mul_of_nonneg_right hSqLeCube (by positivity)
  have hSqLeMul : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 2 * (d + q + 2) := le_mul_of_one_le_right (by positivity) hb
  have hOneLeSq : (1 : ℝ) ≤ (q + 1) ^ 2 := one_le_pow₀ ha
  have hDLeMul : (d + q + 2 : ℝ) ≤ (q + 1) * (d + q + 2) := le_mul_of_one_le_left (by positivity) ha
  have hMulLeSqMul : (q + 1 : ℝ) * (d + q + 2) ≤ (q + 1) ^ 2 * (d + q + 2) := by
    have : (q + 1 : ℝ) ≤ (q + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hParamBound11 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤
      100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2 := by
    have : 8 * (q + 1 : ℝ) ^ 2 * (2 * (q + 1) * (d + q + 2)) = 16 * ((q + 1) ^ 3 * (d + q + 2)) := by ring
    nlinarith
  have hRLePow : (r : ℝ) ≤ (r + 1) ^ 4 := by
    have h2 : (r + 1 : ℝ) ≤ (r + 1) ^ 4 := by
      calc (r + 1 : ℝ) = (r + 1) ^ 1 := (pow_one _).symm
        _ ≤ (r + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hPowLePow : (r : ℝ) ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ hr (by linarith) 4
  have hr1 : (1 : ℝ) ≤ (r + 1) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2, 100 * (d : ℝ) * ((r : ℝ) + 1) ^ 4, ?_, ?_, hParamBound11, ?_, ?_,
    ?_⟩
  · unfold factorizationConstant
    push_cast
    ring
  · nlinarith [mul_nonneg hq hd, mul_nonneg hq hq]
  · nlinarith [mul_le_mul_of_nonneg_left hr1 hd]
  · nlinarith [mul_le_mul_of_nonneg_left hRLePow hd]
  · nlinarith [mul_le_mul_of_nonneg_left hPowLePow hd]

end ShearedFormHeightAndNormBounds

open ShearedFormHeightAndNormBounds in
theorem shear_algebra : ShearedFormHeightAndNormBounds := by
  intro F _ _ q r G B a b R hq hr hB hR hh
  obtain ⟨P, M, hc, hP1, hParamBound11, hPUpper, hM1, hMBound2⟩ := height_threshold_decomposition (finrank ℚ F) q r
  have hL : 1 ≤ onePlusLogAbsDiscriminant F := one_le_lD
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hqNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbc : (0 : ℝ) ≤ cubicDegreeBound2 (finrank ℚ F) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by linarith
  have hQMulNonneg : (0 : ℝ) ≤ q * (finrank ℚ F + q + 1) := mul_nonneg hqNonneg hn.le
  have hQSqBNonneg : (0 : ℝ) ≤ q ^ 2 * B := mul_nonneg (sq_nonneg _) hB
  have hDLNonneg : (0 : ℝ) ≤ finrank ℚ F * onePlusLogAbsDiscriminant F := mul_nonneg hd (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have hLogLeSelf2 : Real.log (2 * (finrank ℚ F + q + 1)) ≤ 2 * (finrank ℚ F + q + 1) :=
    Real.log_le_self (by linarith)
  have hLogLe : Real.log (finrank ℚ F + q + 1) ≤ finrank ℚ F + q + 1 := Real.log_le_self hn.le
  have hLogQLe : Real.log (q + 1) ≤ q + 1 := Real.log_le_self (by linarith)
  have hE : (q : ℝ) * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) ≤
      2 * q * (finrank ℚ F + q + 1) + q + 1 := by
    have := mul_le_mul_of_nonneg_left hLogLeSelf2 hqNonneg
    linarith
  have hBMulLe : (8 * (q : ℝ) ^ 2 + 1) * B ≤ (factorizationConstant (finrank ℚ F) q r : ℝ) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    rw [hc]
    have : (0 : ℝ) ≤ (8 * q ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q) := by positivity
    linarith
  have ho : (factorizationConstant (finrank ℚ F) q r : ℝ) * (onePlusLogAbsDiscriminant F + B) =
      P * onePlusLogAbsDiscriminant F + M * onePlusLogAbsDiscriminant F + cubicDegreeBound2 (finrank ℚ F) * onePlusLogAbsDiscriminant F + (factorizationConstant (finrank ℚ F) q r : ℝ) * B := by
    rw [hc]; ring
  have hPL : P ≤ P * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right hP0 hL
  have hML : (finrank ℚ F : ℝ) * onePlusLogAbsDiscriminant F ≤ M * onePlusLogAbsDiscriminant F := mul_le_mul_of_nonneg_right hPUpper (by linarith)
  have hRLMulLe : (finrank ℚ F : ℝ) * r * onePlusLogAbsDiscriminant F ≤ M * onePlusLogAbsDiscriminant F := mul_le_mul_of_nonneg_right hM1 (by linarith)
  have hMFourth : (finrank ℚ F : ℝ) * r ^ 4 * onePlusLogAbsDiscriminant F ≤ M * onePlusLogAbsDiscriminant F := mul_le_mul_of_nonneg_right hMBound2 (by linarith)
  have hCoeffMulNonneg : 0 ≤ (cubicDegreeBound2 (finrank ℚ F) : ℝ) * onePlusLogAbsDiscriminant F := mul_nonneg hbc (by linarith)
  have hNLeMul : (finrank ℚ F + q + 1 : ℝ) ≤ (finrank ℚ F + q + 1) * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right hn.le hL
  have hRankMulLe2 : (finrank ℚ F + q + 1 + 1 : ℝ) * onePlusLogAbsDiscriminant F ≤ P * onePlusLogAbsDiscriminant F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hMainLt : (finrank ℚ F : ℝ) * onePlusLogAbsDiscriminant F + Real.log (2 * (finrank ℚ F + q + 1)) <
      (factorizationConstant (finrank ℚ F) q r : ℝ) * (onePlusLogAbsDiscriminant F + B) := by
    linarith
  have hnum : R.num ≠ 0 := by
    intro h0
    have hw := hR.placeBound2 (Classical.arbitrary (InfinitePlace F))
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hnum, mul_ne_zero hR.aeval_lead_ne_zero hR.nonzero3.2.2.2, ?_, ?_, ?_⟩
  ·
    have := hR.coeff i
    linarith
  ·
    rw [integer_log_height_eq_log_abs_of_ne_zero5 hR.nonzero3.1]
    have := mul_le_mul_of_nonneg_left hR.hLogScaleLe hr0
    linarith
  ·
    have := hR.absLogLe
    rw [integer_log_height_eq_log_abs_of_ne_zero5 hR.nonzero3.2.1]
    linarith
  ·
    have h1 := hR.denIntLogLe
    have h2 := hR.gcdLogLe
    rw [integer_log_height_eq_log_abs_of_ne_zero5 hR.nonzero3.2.2.1]
    linarith
  ·
    have h1 := (log_house_properties2 F (evalBinaryForm (R.tripleForm G) 0 1) R.baseInt).1
    have h2 : logHouse (evalBinaryForm (R.tripleForm G) 0 1) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) := by
      rw [eval_zero_one_eq_top_coeff hR.baseData20]
      exact hR.coeff _
    have h3 := hR.logHeightLe
    have h4 : (8 * (q : ℝ) ^ 2 + 1) * (q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ≤
        (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q + 1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    unfold ShearedFormData.scaledLeadingCoefficient
    linarith
  ·
    have := hR.numLogLe
    linarith
  ·
    have := hR.denLogLe
    linarith
  ·
    have hsum := sum_mult_log_place_eq_log_norm R.num hnum
    have hProductFormula := sum_place_mult_eq_finrank (F := F)
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (StatementData.ht ((a : F) / b) - finrank ℚ F * onePlusLogAbsDiscriminant F -
        Real.log (2 * (finrank ℚ F + q + 1))) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R.num : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR.placeBound2 w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hProductFormula, hsum] at hle
    have h2 := log_abs_le_integer_log_height3 (Algebra.norm ℤ R.num)
    have h3 : (finrank ℚ F : ℝ) * (StatementData.ht ((a : F) / b) - factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B)) ≤
        (finrank ℚ F : ℝ) * (StatementData.ht ((a : F) / b) - finrank ℚ F * onePlusLogAbsDiscriminant F -
          Real.log (2 * (finrank ℚ F + q + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    unfold logNorm2 at hle
    linarith

end ArithmeticCore.Gadget
