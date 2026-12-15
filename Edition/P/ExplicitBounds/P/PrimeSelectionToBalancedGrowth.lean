/- Reading edition
Uses prime selection and the binary auxiliary construction to derive the required growth
estimate for forms with nonzero evaluation at (1, 0).
-/

import P.ExplicitBounds.B.BinaryGraphConstraintBounds
import P.Roth.R.RothThresholdArithmetic
import P.ExplicitBounds.W.WeightedBinaryFormLowerBound

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials
    MvPolynomial Liouville

theorem prime_selection_to_binary_growth : SelectionImpliesRestrictedRangeBound := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF hFormAtOneZeroNe x y hx hy hxy hxH hYLeScaledX hm hT
  by_contra hcon
  push_neg at hcon
  have hG' := hG
  obtain ⟨_, hh, hFourLeKPlusE, _, _, hhk, hKPlusELeDegree, hdk, hκ, _, _⟩ := hG'
  have hOneLeK2 : 1 ≤ k := by omega
  have hDLeK : d ≤ k := by omega
  have hFourMulDAddTwoLeK : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hkPos : (0 : ℝ) < k := by linarith
  have hKAddELeSmallK : ((K : ℝ) + e) ≤ k := by exact_mod_cast hKPlusELeDegree
  have hFourLeKAddE : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hFourLeKPlusE
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hFormAtOneZeroNe (by simp [evalBinaryPoly])
  have hOneLeCoeffNorm : 1 ≤ binaryPolyCoeffL1Norm F := WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero hF0
  have hLogTensorNonneg : 0 ≤ Real.log (binaryPolyCoeffL1Norm F) := Real.log_nonneg hOneLeCoeffNorm
  obtain ⟨H, hMinInputDef⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← hMinInputDef] at hT hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hHLeX : H ≤ x := hMinInputDef ▸ min_le_left _ _
  have hMinLeY : H ≤ y := hMinInputDef ▸ min_le_right _ _
  have hOneLeH : 1 ≤ H := hMinInputDef ▸ le_min hx1 hy1
  have hMinInputPos : 0 < H := by linarith
  have hxUpper : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hMinInputDef, h2]
      nlinarith
    · rw [hMinInputDef, h2]
      exact h1
  have hyUpper : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast hYLeScaledX
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hMinInputDef, h2]
      exact h1
    · rw [hMinInputDef, h2]
      nlinarith
  obtain ⟨logMinInput, hLogHDef⟩ : ∃ logMinInput : ℝ, logMinInput = Real.log H := ⟨_, rfl⟩
  rw [← hLogHDef] at hT hcon
  unfold logHeightThresholdConstant at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (binaryPolyCoeffL1Norm F) := by linarith
  have hKSuccSqLeProduct : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have hSumLeProduct : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have hProductNonneg : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ logMinInput := by
    have := mul_le_mul_of_nonneg_left hA1 hProductNonneg
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ logMinInput := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (binaryPolyCoeffL1Norm F) ≤ logMinInput := by
    have h1 : (Q : ℝ) * Real.log (binaryPolyCoeffL1Norm F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) =
          Q * Real.log (binaryPolyCoeffL1Norm F) + (((J₀ : ℝ) + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (binaryPolyCoeffL1Norm F)) :=
      mul_le_mul_of_nonneg_right hSumLeProduct (by linarith)
    linarith
  have hCoeffCostLeLogMin : (k : ℝ) * (1 + Real.log (binaryPolyCoeffL1Norm F)) ≤ logMinInput := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (binaryPolyCoeffL1Norm F))
    linarith
  have hDegreeSqLeLogMin : (k : ℝ) * k ≤ logMinInput := by linarith
  have hOneLeLogH : 1 ≤ logMinInput := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hLogMinPos : 0 < logMinInput := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * logMinInput := le_mul_of_one_le_right (by linarith) hOneLeLogH
  have hdLogHNonneg : 0 ≤ (d : ℝ) * logMinInput := mul_nonneg hdNonneg hLogMinPos.le
  have hKappaLogHNonneg : 0 ≤ κ * logMinInput := mul_nonneg hκ hLogMinPos.le
  have hLogDAddTwoUpper : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hIntLogHeightUpper : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → integerLogHeight v ≤ Real.log ((d : ℝ) + 2) +
      logMinInput := by
    intro v hv1 hvUpper
    have hvPos2 : (0 : ℝ) < v := by linarith
    have hvNeZero : v ≠ 0 := by exact_mod_cast hvPos2.ne'
    have hDegreePlusTwoNe : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [WeightedRothBounds.Liouville.integer_log_height_eq_log_abs_of_ne_zero hvNeZero, abs_of_pos hvPos2,
        hLogHDef, ← Real.log_mul hDegreePlusTwoNe
        hMinInputPos.ne']
    exact Real.log_le_log hvPos2 hvUpper
  have hLogHLeHeight : ∀ v : ℤ, H ≤ (v : ℝ) → logMinInput ≤ integerLogHeight v := by
    intro v hHLeV
    have hvPos2 : (0 : ℝ) < v := by linarith
    have hvNeZero : v ≠ 0 := by exact_mod_cast hvPos2.ne'
    rw [WeightedRothBounds.Liouville.integer_log_height_eq_log_abs_of_ne_zero hvNeZero, abs_of_pos hvPos2, hLogHDef]
    exact Real.log_le_log hMinInputPos hHLeV
  have hxLogHeightUpper := hIntLogHeightUpper x hx1 hxUpper
  have hyLogHeightUpper := hIntLogHeightUpper y hy1 hyUpper
  have hLogMinLeHeightX := hLogHLeHeight x hHLeX
  have hLogHLeYHeight := hLogHLeHeight y hMinLeY
  have hLogFactorLe : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ logMinInput := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hKAddELeSmallK h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 hkPos.le
    linarith
  have hlm : integerLogHeight (evalBinaryPoly F x y) = Real.log |(evalBinaryPoly F x y : ℝ)| :=
      WeightedRothBounds.Liouville.integer_log_height_eq_log_abs_of_ne_zero hm
  have hEvalHeightNonneg : 0 ≤ integerLogHeight (evalBinaryPoly F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, hJEq⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * logMinInput := ⟨_, rfl⟩
  have hScalePos : 0 < J := by
    rw [hJEq]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this hLogMinPos
  have hJDivFour : J / 4 = ((d : ℝ) + 2) * logMinInput := by rw [hJEq]; ring
  have hScaleLeJ : logMinInput ≤ J := by rw [hJEq]; linarith
  obtain ⟨lam, hLamEq⟩ : ∃ lam : ℝ, lam = logMinInput / J := ⟨_, rfl⟩
  obtain ⟨s, hSEq⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hSEq]; positivity
  have hLamNonneg : 0 ≤ lam := by
    rw [hLamEq]
    exact div_nonneg hLogMinPos.le hScalePos.le
  obtain ⟨τ, hWeightVectorDef⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => integerLogHeight (graphPoint F x y l) / J := ⟨_, rfl⟩
  have hTauMulJ : ∀ l, τ l * J = integerLogHeight (graphPoint F x y l) := fun l => by rw [hWeightVectorDef,
      div_mul_cancel₀ _ hScalePos.ne']
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => by
    rw [hWeightVectorDef]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hScalePos.le
  have hCoordZeroEqX : graphPoint F x y 0 = x := rfl
  have hGraphSecondEqY : graphPoint F x y 1 = y := rfl
  have hz2 : graphPoint F x y 2 = evalBinaryPoly F x y := rfl
  have hzJ : ∀ l, integerLogHeight (graphPoint F x y l) ≤ J / 4 := by
    intro l
    rw [hJDivFour]
    fin_cases l
    · show integerLogHeight x ≤ _
      linarith
    · show integerLogHeight y ≤ _
      linarith
    · show integerLogHeight (evalBinaryPoly F x y) ≤ _
      linarith
  have hDivJLeMulLam : ∀ a c : ℝ, a ≤ c * logMinInput → a / J ≤ c * lam := fun a c h => by
    rw [hLamEq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hScalePos.le
  have hLogDAddTwoBound : Real.log ((d : ℝ) + 2) ≤ s * logMinInput := by
    rw [hSEq, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, hDSpec, produceNonvanishingAux⟩ := hN F hF hFormAtOneZeroNe
  have hExcludedProductNe : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have hExcludedProductHeight : integerLogHeight (x * y * D) ≤ k * J := by
    have h1 := WeightedRothBounds.Liouville.integer_log_height_mul_le4 (x * y) D
    have h2 := WeightedRothBounds.Liouville.integer_log_height_mul_le4 x y
    have hOneLeK3 : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK2
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left hScalePos.le hOneLeK3
    linarith
  have hTauApply : ∀ l, τ l = integerLogHeight (graphPoint F x y l) / J := fun l => by rw [hWeightVectorDef]
  obtain ⟨p, hp, hPrimeAvoidsProduct, hkp, hAllNullEvaluationsZero⟩ := hC J (graphPoint F x y)
      (graphRelationPoly F) rothCoordinateMonomials (rothMonomialExponents K (3 * h)) τ
    (rothVanishingThresholds (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(hTauMulJ l).ge, le_of_mul_le_mul_right (by rw [hTauMulJ l]; linarith [hzJ l]) hScalePos⟩)
    (fun i => ⟨graph_relation_polynomial_bound hF.1 hDLeK hOneLeK2 hOneLeCoeffNorm (hQl.trans hScaleLeJ) i,
        eval_graph_relation_eq_zero F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨hGamma, hGammaAux⟩ := rothFirstThreshold_bounds hG hLogMinPos hLogHLeYHeight hJEq hLamEq hSEq
        refine ⟨fun f => ⟨binary_constraint_polynomial_bound hOneLeK2 hScalePos.le 0 f, ?_, ?_, ?_⟩, ?_, hGamma, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [eval_binary_constraint_zero]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [eval_binary_constraint_zero]
          fin_cases f
          · exact hzJ 1
          · show integerLogHeight 1 ≤ J / 4
            rw [WeightedRothBounds.Liouville.integer_log_height_eq_zero_of_abs_le_one (by norm_num)]
            positivity
        · intro f f' hff
          rw [eval_binary_constraint_zero, eval_binary_constraint_zero]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, eval_binary_constraint_zero, eval_binary_constraint_zero]
          show _ ≤ ((K : ℕ) : ℝ) * (integerLogHeight y / J) + ((0 : ℕ) : ℝ) * (integerLogHeight 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact hGammaAux
      · obtain ⟨hLhsBound, hRhsBound⟩ := rothSecondThreshold_bounds hG hLogMinPos hLogMinLeHeightX hLogHLeYHeight hJEq hLamEq hSEq
        refine ⟨fun f => ⟨binary_constraint_polynomial_bound hOneLeK2 hScalePos.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, hLhsBound, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [eval_binary_constraint_succ]
          fin_cases f
          · exact hx
          · exact hy
        · rw [eval_binary_constraint_succ]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [eval_binary_constraint_succ, eval_binary_constraint_succ]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, eval_binary_constraint_succ, eval_binary_constraint_succ]
          exact hRhsBound
      · omega)
    hExcludedProductNe hExcludedProductHeight
  have hTauZeroBound : τ 0 ≤ (1 + s) * lam := by
    rw [hTauApply 0]
    exact hDivJLeMulLam _ _ (by rw [hCoordZeroEqX]; linarith)
  have hTauOneBound : τ 1 ≤ (1 + s) * lam := by
    rw [hTauApply 1]
    exact hDivJLeMulLam _ _ (by rw [hGraphSecondEqY]; linarith)
  have hTauTwoBound : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [hTauApply 2]
    refine hDivJLeMulLam _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg hdNonneg hs0) hLogMinPos.le
    linarith
  obtain ⟨P, hP, hAuxEvaluationNe⟩ := produceNonvanishingAux x y hx hy hxy hm p hp hkp hPrimeAvoidsProduct lam
      s τ hLamNonneg hs0 (hTauNonneg 0) hTauZeroBound (hTauNonneg 1)
      hTauOneBound (hTauNonneg 2) hTauTwoBound
  exact hAuxEvaluationNe (hAllNullEvaluationsZero P hP)

end ArithBounds.RothTheorem2
