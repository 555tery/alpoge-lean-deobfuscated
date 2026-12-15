/- Reading edition
Proves a bound statement for packaged curve data with an explicit constant function,
unpacking solution hypotheses and height assumptions to bound the relevant solution
quantities.
-/

import P.ExplicitBounds.C.CurveTransferParametersAndStatements

noncomputable section
namespace ArithBounds.EffectiveMordell2
open ArithmeticCore
open NumberField Polynomial _root_.ArithBounds.Curves2

theorem large_height_auxiliary_construction : LargeHeightAuxiliaryConstruction curveHeightMultiplier := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hHeightAboveScaledCost hJt
  rw [← zero_add Q] at hHeightAboveScaledCost
  obtain ⟨scaleX, hX1, hXD, hXAux⟩ := height_bound_or_integral_model a N d F hd G α β lam hD s t hst
  have hc1 := (le_threshold_bounds (Curves2.combinedConstant
      (Curves2.heightReductionConstant Curves2.heightConstant3)
    Curves2.cubicConstant) (Curves2.sumConstants
        (Curves2.curveHeightBound Curves2.heightConstant3) Curves2.combinedHeightConstant2)
    (Curves2.resultantDegreeConstant Curves2.heightConstant3) a N d 0 Q).2.2.2.1
  have hcR : (Curves2.combinedConstant (Curves2.heightReductionConstant Curves2.heightConstant3)
      Curves2.cubicConstant a N d : ℝ) *
      dataHeight G α β lam < StatementData.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans hHeightAboveScaledCost
  rcases hXAux with hFirstCase | ⟨poly4, α₁, β₁, cofactor, m0, z, hPoly5, hData5, hCoeffHeight6, hFirstBound8,
      hBaseBound8, hSlotBound3, hScaleNonneg5, hzSpec8, hz,
    hlo, hHigh3, hm0, hZNonneg3, hPairZeroOne, hxz⟩
  · linarith
  obtain ⟨E₃, hEThree, hEThreeBound, hEThreeSpec⟩ := exists_curve_data_reduction_exception a N d F hd poly4 α₁ β₁ cofactor _
    (by positivity) hPoly5 hData5 hPairZeroOne hCoeffHeight6 hFirstBound8 hBaseBound8 hSlotBound3
  set c1 := Curves2.combinedConstant (Curves2.heightReductionConstant Curves2.heightConstant3)
      Curves2.cubicConstant
  have hΛ : 0 ≤ (c1 a N d : ℝ) * dataHeight G α β lam := by positivity
  have hLogHouseZZero : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      StatementData.ht t + c1 a N d * dataHeight G α β lam := by simpa [Curves2.fiveVariableWeights] using hz 0
  have hLogHouseZTwo : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      StatementData.ht t + c1 a N d * dataHeight G α β lam := by simpa [Curves2.fiveVariableWeights] using hz 2
  obtain ⟨E, hENonneg, hEBound, hESpec, hPair⟩ := exists_point_reduction_exception a N d F hd poly4 m0 z E₃ _ _ hΛ
    (by linarith) hEThree hPoly5 hCoeffHeight6 hScaleNonneg5 hLogHouseZZero hLogHouseZTwo hm0 hZNonneg3
        hPairZeroOne hxz fun q => (hzSpec8 q).2.2
  obtain ⟨hJPos, -, hQLe, hQBound, hTauNonneg, hTauEstimate, hTauUpper, hTauZero, hLogX, hPrelimBound, hParameterBound⟩ :=
    large_height_scale_estimates c1 (Curves2.sumConstants (Curves2.curveHeightBound Curves2.heightConstant3)
        Curves2.combinedHeightConstant2)
      (Curves2.resultantDegreeConstant Curves2.heightConstant3) a N d 0 Q hD.a1 hD.N2 scaleX _ _ _
          (integerLogHeight E) hX1 hHeightAboveScaledCost hlo hHigh3
      (by linarith)
  have hJLeHeight : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * StatementData.ht t :=
    hJt.trans (le_mul_of_one_le_left ((Nat.cast_nonneg J₀).trans hJt)
      (by exact_mod_cast (by omega : 1 ≤ 10 * max a d)))
  generalize ((10 * max a d : ℕ) : ℝ) * StatementData.ht t = J at *
  generalize (StatementData.ht t + c1 a N d * dataHeight G α β lam) / J = τ at *
  refine ⟨J, poly4, m0, z, τ, E, hJLeHeight, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans hQLe,
    hTauNonneg, fun l => ⟨?_, ?_⟩, fun i => ⟨(hzSpec8 i).1, fun m => ?_, (hzSpec8 i).2.2⟩, hLogX, hPrelimBound, hENonneg, hParameterBound,
    fun p _ σ hPrimeAvoidsExcluded hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(Curves2.fiveVariableWeights a l)) * hTauEstimate)
  · fin_cases l <;> simp [Curves2.fiveVariableWeights] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((hzSpec8 i).2.1 m) (Nat.cast_nonneg Q)).trans hQBound
  · obtain ⟨hWittRingAdmissible, hValRatio, hDerivativeNormAtPointNe, hx', hm', hLiftedRelationsVanish⟩ := hPair p σ hPrimeAvoidsExcluded
    exact ⟨_, _, _, hWittRingAdmissible, hEThreeSpec p σ (fun h => hPrimeAvoidsExcluded (h.trans hEBound)) hkp,
        hValRatio, hDerivativeNormAtPointNe, hx', hm', hLiftedRelationsVanish⟩

end ArithBounds.EffectiveMordell2
