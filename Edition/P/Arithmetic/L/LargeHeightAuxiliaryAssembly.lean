/- Reading edition
Combines constant and finiteness ingredients to build the large-height auxiliary
construction with an assembled threshold, then instantiates it from resultant and related
inputs.
-/

import P.Arithmetic.P.PlaneCurveHeightBoundPipeline
import P.Arithmetic.C.CombinedHeightThresholdAssembly
import P.Arithmetic.B.BivariatePolynomialMatrixRankCriteria
import P.Arithmetic.P.PolynomialMatrixEntryHouseBounds

noncomputable section
namespace ArithmeticCore.ControlledApproximation
open NumberField Polynomial D

theorem auxiliary_construction_of_components {c1 finiteness_branch_of_auxiliary_results widthFactor : ℕ → ℕ → ℕ → ℕ} (h1 : ReductionOrSmallHeightStatement c1) (h3 : FullDataModPStatement finiteness_branch_of_auxiliary_results)
    (h4 : ParameterArithmeticStatement c1 finiteness_branch_of_auxiliary_results widthFactor) (h5 : AuxiliaryNonvanishingModPStatement widthFactor) : WittSolutionBound (D.combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hJs hJt
  obtain ⟨auxX, hX1, hXD, hCases⟩ := h1 a N d F hd G α β lam hD s t hst
  have hGeomLe : ((D.combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (0 + Q + 1) : ℕ) : ℝ) * curveComplexity G α β lam < StatementData.ht t := by
    rw [zero_add]
    exact hJs
  have hLeading : c1 a N d ≤ D.combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (0 + Q + 1) :=
    le_trans (Nat.le_succ _) (combined_bound_dominates c1 finiteness_branch_of_auxiliary_results widthFactor a N d 0 Q).2.2.2.1
  have hcR : (c1 a N d : ℝ) * curveComplexity G α β lam ≤
      ((D.combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (0 + Q + 1) : ℕ) : ℝ) * curveComplexity G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hLeading) (by linarith)
  rcases hCases with hFirstCase | ⟨ParameterInputIndex, α₁, β₁, auxPoly4, m0, z, hRootSpec8, hDegBound20, hCoeffLogHouse, hAlphaLog, hLogBound45, hClosed4, hLowBound5, hRangeSpec, hz, hlo, affine_height_linear_forms_le_add_const, hm0, hZNonneg3,
    hPairZeroOne, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * curveComplexity G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ StatementData.ht t + c1 a N d * curveComplexity G α β lam := by linarith
  obtain ⟨E₃, hEThree, hEThreeBound, hEThreeAux⟩ := h3 a N d F hd ParameterInputIndex α₁ β₁ auxPoly4 _ hΛ hRootSpec8 hDegBound20 hPairZeroOne hCoeffLogHouse hAlphaLog hLogBound45 hClosed4
  have hLogHouseZeroLe : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ StatementData.ht t + c1 a N d * curveComplexity G α β lam := by
    simpa [wt] using hz 0
  have hLogHouseTwoLe : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ StatementData.ht t + c1 a N d * curveComplexity G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, hENonneg, hEBound, hLAux, hPair⟩ := h5 a N d F hd ParameterInputIndex m0 z E₃ _ _ hΛ hL hEThree hRootSpec8 hCoeffLogHouse hLowBound5 hLogHouseZeroLe hLogHouseTwoLe hm0 hZNonneg3 hPairZeroOne hxz
    (fun q => (hRangeSpec q).2.2)
  obtain ⟨hJPos, -, hQLe, hQBound, hTauNonneg, hTauEstimate, hTauUpper, hTauZero, hLogX, hPrelimBound, hParameterBound⟩ :=
    h4 a N d 0 Q hD.a1 hD.N2 auxX (curveComplexity G α β lam) (StatementData.ht t) (integerLogHeight (Algebra.norm ℤ (z 0))) (integerLogHeight E) hX1 hGeomLe hlo affine_height_linear_forms_le_add_const
      (by linarith)
  have hm1 : (1 : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    have := hD.a1
    exact_mod_cast (by omega : 1 ≤ 10 * max a d)
  have hJLeHeight : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * StatementData.ht t :=
    le_trans hJt (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg J₀) hJt) hm1)
  generalize ((10 * max a d : ℕ) : ℝ) * StatementData.ht t = J at *
  generalize (StatementData.ht t + c1 a N d * curveComplexity G α β lam) / J = τ at *
  refine ⟨J, ParameterInputIndex, m0, z, τ, E, hJLeHeight, ?_, hTauNonneg, ?_, ?_, hLogX, hPrelimBound, hENonneg, hParameterBound, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) hQLe
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (StatementData.ht t + c1 a N d * curveComplexity G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * hTauEstimate
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(hRangeSpec i).1, fun m => ?_, (hRangeSpec i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((hRangeSpec i).2.1 m) (Nat.cast_nonneg Q)) hQBound
  · intro p _ σ hPM hkp
    obtain ⟨hFirstMoment, hValRatio, hXSubNe, hx', hm', hSumZero⟩ := hPair p σ hPM
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => hPM (dvd_trans h hEBound)
    exact ⟨_, _, _, hFirstMoment, hEThreeAux p σ hp3 hkp, hValRatio, hXSubNe, hx', hm', hSumZero⟩

theorem auxiliary_construction_holds : AuxiliaryConstructionFromInputs := fun hs hq =>
  auxiliary_construction_of_components (combine_height_estimates (root_height_bound_of_resultant_bound hs) hq)
    (combine_specialization_bounds (divisor_degree_mod_p_of_auxiliary exists_integer_preserving_rank map_bivariate_adjoin_root_norm hs)
      (factorReduction_bound_holds polynomial_matrix_rank_criteria matrix_entry_log_house_bounds exists_integer_preserving_rank constant_mod_of_curve_derivation homogeneous_factor_bounds))
    (height_estimate_of_threshold_bounds _ _ _) (reduction_bound_of_coefficient_bounds map_bivariate_adjoin_root_norm hs)

end ArithmeticCore.ControlledApproximation
