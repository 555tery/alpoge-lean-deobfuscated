/- Reading edition
Combines an integral model alternative with explicit numerical estimates to obtain
integral curve data and reduction conditions when the parameter height exceeds a specified
threshold.
-/

import P.ExplicitBounds.E.EffectiveIrreducibilityUnderReduction
import P.ExplicitBounds.E.ExceptionalPrimesForCurvePointReduction
import P.ExplicitBounds.I.IntegralCurveModelHeightReduction
import P.ExplicitBounds.B.BoundedIntegralCurveCoordinates

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore ArithmeticCore.D AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def combinedConstant (cm baseBound5 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + baseBound5 a N d * (cm a N d + 1)

private theorem one_add_log_discr_le_input_height {F : Type} [Field F] [NumberField F]
    (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) :
    1 + Real.log |(discr F : ℝ)| ≤ dataHeight G α β lam := by
  unfold dataHeight
  linarith [nested_coeff_height_sum_nonneg G, ht_nonneg α, ht_nonneg β, polyHeight_nonneg lam]

theorem height_bound_or_integral_model :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      1 ≤ d ∧ 1 ≤ dataHeight G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ dataHeight G α β lam ∧
      (StatementData.ht t ≤ (combinedConstant (heightReductionConstant heightConstant3) cubicConstant) a N d *
        dataHeight G α β lam ∨
       ∃ (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (cofactor : MvPolynomial (Fin 2) (𝓞 F))
         (m0 : 𝓞 F)
         (z : Fin 5 → 𝓞 F),
        WeightedMonicFormOverRing a N poly4 ∧
        WeightedCurveData a N (mapToField poly4) (α₁ : F) (β₁ : F) (cofactor.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) : F))) ≤ (combinedConstant
          (heightReductionConstant heightConstant3) cubicConstant) a N d * dataHeight G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (combinedConstant (heightReductionConstant
          heightConstant3) cubicConstant) a N d * dataHeight G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (combinedConstant (heightReductionConstant
          heightConstant3) cubicConstant) a N d * dataHeight G α β lam ∧
        (∀ m, Real.log (max 1 (house ((cofactor.coeff m : 𝓞 F) : F))) ≤ (combinedConstant (heightReductionConstant
          heightConstant3) cubicConstant) a N d * dataHeight G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ (combinedConstant (heightReductionConstant
          heightConstant3) cubicConstant) a N d * dataHeight G α β lam ∧
        (∀ i, (curveRelations poly4 m0 i).totalDegree ≤ curveSelectionDegreeBound a N d ∧
          (∀ m, Real.log (max 1 (house (((curveRelations poly4 m0 i).coeff m : 𝓞 F) : F))) ≤
            (combinedConstant (heightReductionConstant heightConstant3) cubicConstant) a N d *
              dataHeight G α β lam) ∧
          MvPolynomial.eval z (curveRelations poly4 m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ fiveVariableWeights a l * (StatementData.ht t +
          (combinedConstant (heightReductionConstant heightConstant3) cubicConstant) a N d * dataHeight
            G α β lam)) ∧
        (d : ℝ) * (StatementData.ht t - (combinedConstant (heightReductionConstant heightConstant3)
          cubicConstant) a N d * dataHeight G α β lam) ≤ integerLogHeight (Algebra.norm ℤ (z 0)) ∧
        integerLogHeight (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (StatementData.ht t + (combinedConstant (heightReductionConstant
          heightConstant3) cubicConstant) a N d * dataHeight G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (normInAdjoinRoot (mapToField poly4) (derivative
          (mapToField poly4))) ≠ 0) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX := one_add_log_discr_le_input_height G α β lam
  have hL := log_abs_discr_nonneg4 F
  refine ⟨hd ▸ Module.finrank_pos, by linarith, hX, ?_⟩
  have hScaleNonneg5 : (0 : ℝ) ≤ heightReductionConstant heightConstant3 a N d := Nat.cast_nonneg _
  have hCastBoundNonneg : (0 : ℝ) ≤ cubicConstant a N d := Nat.cast_nonneg _
  have hc : (combinedConstant (heightReductionConstant heightConstant3) cubicConstant a N d : ℝ) =
      heightReductionConstant heightConstant3 a N d +
        cubicConstant a N d * (heightReductionConstant heightConstant3 a N d + 1) := by
    push_cast [combinedConstant]
    ring
  rw [hc]
  rcases height_bound_or_exists_bounded_point a N d F hd G α β lam hD s t hst with hDegenerate |
    ⟨poly4, α₁, β₁, cofactor, s', t', hPoly5, hData5, hCoeffHeight6, hFirstBound8, hBaseBound8, hSlotBound3,
        hPairZeroOne, h1t, hRoot5, hlo, hHigh3, hw⟩
  · left
    have h1 : (0 : ℝ) ≤ heightReductionConstant heightConstant3 a N d + 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg hCastBoundNonneg h1) (by linarith : (0 : ℝ) ≤ dataHeight G α β lam)]
  right
  obtain ⟨m0, z, hzSpec8, hm0, hz, hLo, hFix, hMZeroAux, hZNonneg3, hxz⟩ :=
    exists_bounded_integral_coordinates a N d F hd poly4 s' t' _ (mul_nonneg hScaleNonneg5 (by linarith)) hD.a1 hD.N2
      hPoly5 hCoeffHeight6 hPairZeroOne h1t hRoot5 hw
  generalize dataHeight G α β lam = X at *
  generalize (heightReductionConstant heightConstant3 a N d : ℝ) = cm at *
  generalize (cubicConstant a N d : ℝ) = baseBound5 at *
  have hXNonneg4 : 0 ≤ X := by linarith
  have hCMXLeExpanded : cm * X ≤ (cm + baseBound5 * (cm + 1)) * X := by
    nlinarith [mul_nonneg (mul_nonneg hCastBoundNonneg (by linarith : 0 ≤ cm + 1)) hXNonneg4]
  have hDiscrLogBound : baseBound5 * (1 + cm * X + Real.log |(discr F : ℝ)|) ≤ (cm + baseBound5 * (cm + 1)) * X := by
    nlinarith [mul_nonneg hCastBoundNonneg (sub_nonneg.2 hX), mul_nonneg hScaleNonneg5 hXNonneg4]
  have hqm : baseBound5 * (1 + cm * X + Real.log |(discr F : ℝ)|) + cm * X ≤ (cm + baseBound5 * (cm + 1)) * X := by
    nlinarith [mul_nonneg hCastBoundNonneg (sub_nonneg.2 hX)]
  have hCastDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨poly4, α₁, β₁, cofactor, m0, z, hPoly5, hData5, fun i m => (hCoeffHeight6 i m).trans hCMXLeExpanded,
      hFirstBound8.trans hCMXLeExpanded,
    hBaseBound8.trans hCMXLeExpanded, fun m => (hSlotBound3 m).trans hCMXLeExpanded, hm0.trans hDiscrLogBound,
    fun i => ⟨(hzSpec8 i).1, fun m => ((hzSpec8 i).2.1 m).trans hDiscrLogBound, (hzSpec8 i).2.2⟩, fun l => ?_, ?_, ?_,
    hMZeroAux, hZNonneg3, hPairZeroOne, hxz⟩
  · have hwt : 0 ≤ fiveVariableWeights a l := by fin_cases l <;> simp [fiveVariableWeights]
    exact (hz l).trans (mul_le_mul_of_nonneg_left (by linarith) hwt)
  · exact (mul_le_mul_of_nonneg_left (by linarith) hCastDNonneg).trans hLo
  · exact hFix.trans (mul_le_mul_of_nonneg_left (by linarith) hCastDNonneg)

def heightThreshold3 (c1 cSecond cThird : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (cSecond a N d + cThird a N d + 1) * (4 * witnessWeightBound a N + 4)

theorem le_threshold_bounds (c1 cSecond cThird : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ heightThreshold3 c1 cSecond cThird a N d * (J₀ + Q + 1) ∧
    Q ≤ heightThreshold3 c1 cSecond cThird a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ heightThreshold3 c1 cSecond cThird a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ heightThreshold3 c1 cSecond cThird a N d * (J₀ + Q + 1) ∧
    (cSecond a N d + cThird a N d) * (c1 a N d + 1) ≤ heightThreshold3 c1 cSecond cThird a N d * (J₀ + Q + 1) ∧
    2 * (2 * witnessWeightBound a N + 1) * c1 a N d ≤ heightThreshold3 c1 cSecond cThird a N d * (J₀ + Q + 1) := by
  unfold heightThreshold3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (cSecond a N d + cThird a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (cSecond a N d + cThird a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * witnessWeightBound a N + 1) * c1 a N d ≤
          (c1 a N d + 1) * 1 * (4 * witnessWeightBound a N + 4) * 1 := by
          nlinarith
      _ ≤ _ := by gcongr <;> omega

private theorem scale_factor_lower_bounds {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * curveSelectionDegreeBound a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * curveSelectionDegreeBound a N d := by
  unfold curveSelectionDegreeBound relationWeightCutoff
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have hOneLeMax : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (witnessWeightBound a N + 100 * a ^ 2 * N ^         4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (witnessWeightBound a N + 100 * a ^ 2 *        N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (witnessWeightBound a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (witnessWeightBound a N + 100 * a ^ 2 * N ^ 4 +        5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem large_height_scale_estimates (c1 cSecond cThird : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((heightThreshold3 c1 cSecond cThird a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (cSecond a N d : ℝ) * (1 + c1 a N d * X) + cThird a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d :
        ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * witnessWeightBound a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / curveSelectionDegreeBound a N d ≤
        (witnessWeightBound a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ curveSelectionDegreeBound a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX hHPos hlo hHigh3 hEMem7
  obtain ⟨boundExponent, hKAddTwo, hExponentAux, hExponentBound, hFurtherBound, hFinalBound⟩ :=
      le_threshold_bounds c1 cSecond cThird a N d J₀ Q
  obtain ⟨s1, s2⟩ := scale_factor_lower_bounds ha hN hd
  have hXNonneg4 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ heightThreshold3 c1 cSecond cThird a N d * (J₀ + Q + 1) → (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hXNonneg4) hHPos
  have e1 := below _ boundExponent
  have e2 := below _ hKAddTwo
  have hAuxBelow := below _ hExponentAux
  have hExponentBelow := below _ hExponentBound
  have hFurtherBelow := below _ hFurtherBound
  have hFinalBelow := below _ hFinalBound
  push_cast at e1 e2 hAuxBelow hExponentBelow hFurtherBelow hFinalBelow
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * curveSelectionDegreeBound a N d := by
    exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * curveSelectionDegreeBound a N d := by
    exact_mod_cast s2
  have hTenALeTenMax : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have hTenDLeTenMax : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have hOneLeCastA : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hOneLeCastD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hCastBoundPos : (0 : ℝ) < curveSelectionDegreeBound a N d := by
    have : 0 < curveSelectionDegreeBound a N d := by
      unfold curveSelectionDegreeBound relationWeightCutoff; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (curveSelectionDegreeBound a N d : ℝ)
  set n : ℝ := (witnessWeightBound a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hNNonneg : 0 ≤ n := Nat.cast_nonneg _
  have hCXNonneg : 0 ≤ c * X := mul_nonneg hc0 hXNonneg4
  have hHPos2 : 0 < h := by linarith
  have hMHPos : 0 < m * h := mul_pos (by linarith) hHPos2
  have hTenHLeMH : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) hHPos2.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨hMHPos, ?_, by linarith, by linarith, div_nonneg (by linarith) hMHPos.le,
    div_mul_cancel₀ _ hMHPos.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ hMHPos]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hMHPos]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right hTenALeTenMax hHPos2.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right hTenDLeTenMax hHPos2.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left hFinalBelow.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have hInvKLeRatio : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ hCastBoundPos hMHPos]
      linarith [mul_le_mul_of_nonneg_right key hCastBoundPos.le, mul_le_mul_of_nonneg_right r1 hHPos2.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((cSecond a N d : ℝ) + cThird a N d) * (1 + c * X) ≤
        ((cSecond a N d : ℝ) + cThird a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 hHPos2.le]

def integralReductionThreshold (baseBound5 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  heightThreshold3 (combinedConstant (heightReductionConstant heightConstant3) baseBound5)
    (sumConstants (curveHeightBound heightConstant3) combinedHeightConstant2) (resultantDegreeConstant heightConstant3)

theorem large_height_integral_reduction : LargeHeightReductionStatement (integralReductionThreshold cubicConstant) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hHPos
  obtain ⟨scaleX, hX1, hXD, hXAux⟩ := height_bound_or_integral_model a N d F hd G α β lam hD s t hst
  have hc1 := (le_threshold_bounds (combinedConstant (heightReductionConstant heightConstant3)
    cubicConstant) (sumConstants (curveHeightBound heightConstant3) combinedHeightConstant2)
    (resultantDegreeConstant heightConstant3) a N d J₀ Q).2.2.2.1
  have hcR : (combinedConstant (heightReductionConstant heightConstant3) cubicConstant a N d : ℝ) *
      dataHeight G α β lam < StatementData.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans hHPos
  rcases hXAux with hDegenerate | ⟨poly4, α₁, β₁, cofactor, m0, z, hPoly5, hData5, hCoeffHeight6, hFirstBound8,
      hBaseBound8, hSlotBound3, hScaleNonneg5, hzSpec8, hz,
    hlo, hHigh3, hm0, hZNonneg3, hPairZeroOne, hxz⟩
  · linarith
  obtain ⟨E₃, hEThree, hEThreeBound, hEThreeSpec⟩ := exists_curve_data_reduction_exception a N d F hd poly4 α₁ β₁ cofactor _
    (by positivity) hPoly5 hData5 hPairZeroOne hCoeffHeight6 hFirstBound8 hBaseBound8 hSlotBound3
  set c1 := combinedConstant (heightReductionConstant heightConstant3) cubicConstant
  have hΛ : 0 ≤ (c1 a N d : ℝ) * dataHeight G α β lam := by positivity
  have hLogHouseZZero : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      StatementData.ht t + c1 a N d * dataHeight G α β lam := by simpa [fiveVariableWeights] using hz 0
  have hLogHouseZTwo : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      StatementData.ht t + c1 a N d * dataHeight G α β lam := by simpa [fiveVariableWeights] using hz 2
  obtain ⟨E, hENonneg, hEBound, hEMem7, hPair⟩ := exists_point_reduction_exception a N d F hd poly4 m0 z E₃ _ _ hΛ
    (by linarith) hEThree hPoly5 hCoeffHeight6 hScaleNonneg5 hLogHouseZZero hLogHouseZTwo hm0 hZNonneg3
        hPairZeroOne hxz fun q => (hzSpec8 q).2.2
  obtain ⟨hJPos, hJNonneg, hQLe, hQAux, hTauNonneg, hTauEstimate, hTauUpper, hTauZero, hLogX, hPrelimBound, hParameterBound⟩ :=
    large_height_scale_estimates c1 (sumConstants (curveHeightBound heightConstant3) combinedHeightConstant2)
      (resultantDegreeConstant heightConstant3) a N d J₀ Q hD.a1 hD.N2 scaleX _ _ _ (integerLogHeight E) hX1 hHPos hlo hHigh3
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * StatementData.ht t = J at *
  generalize (StatementData.ht t + c1 a N d * dataHeight G α β lam) / J = τ at *
  refine ⟨J, poly4, m0, z, τ, E, hJNonneg, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans hQLe,
    hTauNonneg, fun l => ⟨?_, ?_⟩, fun i => ⟨(hzSpec8 i).1, fun m => ?_, (hzSpec8 i).2.2⟩, hLogX, hPrelimBound, hENonneg, hParameterBound,
    fun p _ σ hEAuxBound hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(fiveVariableWeights a l)) * hTauEstimate)
  · fin_cases l <;> simp [fiveVariableWeights] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((hzSpec8 i).2.1 m) (Nat.cast_nonneg Q)).trans hQAux
  · obtain ⟨hFirstMoment, hValRatio, hXSubNe, hx', hm', hSumZero⟩ := hPair p σ hEAuxBound
    exact ⟨_, _, _, hFirstMoment, hEThreeSpec p σ (fun h => hEAuxBound (h.trans hEBound)) hkp, hValRatio, hXSubNe, hx', hm', hSumZero⟩

end ArithBounds.Curves2
