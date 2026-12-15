/- Reading edition
Combines two quadratic error conditions and derivative estimates for pairs (0,1) and (2,3)
to obtain an approximation for pair (0,2) with bound m/‖v‖.
-/

import P.Arithmetic.D.DiagonalOcticFinitenessReductions
import P.Arithmetic.V.ValueContextApproximation

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem cross_pair_approximation_bound : CrossPairApproximationBound := by
  intro K F _ _ _ _ _ _ D a la h2 hR v j k k' m hm hWitness hj hA hB h12 hThreeLtFour v0
  haveI := hR.residue_structure
  obtain ⟨C, hx, hz, hp, hz', hProductEq6⟩ := hR.exists_curveData h2
  rcases le_or_gt ‖v‖ m with hvm | hvm
  · refine ⟨0, le_of_nu_le ?_⟩
    rw [map_zero, zero_mul, zero_mul, sub_zero]
    exact ((hR.1.le 0 2).2.chartBound5).trans ((one_le_div (norm_pos_iff.2 v0)).2 hvm)
  have hv1 := hWitness.le
  have hj1 : ‖j‖ ≤ 1 := hj.trans hv1
  have hT : ∀ (R : ReductionSystem K (a 1)) x, R.ρ x (encoding_of_combined_input K (a 1)) ≠ 0 := fun R x e =>
    R.reduced_theta_diff_mem_constants x (by rw [e]; exact (R.G x).C.zero_mem)
  have hA' : o153732 ((C.z - 1) ^ 2 + constOfNormLeOne j hj1 * (C.z - 1) - (constOfNormLeOne v hv1 * (1 +
      encoding_of_combined_input K (a 1))) ^ 2) <
      o153732 (constOfNormLeOne v hv1 : nuUnitBall K (a 1)) ^ 2 := by
    rw [size_bounded_scalar]
    have e : (((C.z - 1) ^ 2 + constOfNormLeOne j hj1 * (C.z - 1) - (constOfNormLeOne v hv1 * (1 +
        encoding_of_combined_input K (a 1))) ^ 2 : nuUnitBall K (a 1)) : F) =
        secondMinusOne a ^ 2 + algebraMap K F j * secondMinusOne a - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [secondMinusOne, ← hz]; push_cast [constLift_coe, coe_T2]; all_goals ring
    exact (congrArg (nu2 K (a 1)) e).trans_lt (StrictLe.nu2 h2 (pow_pos (norm_pos_iff.2 v0) 2) hA)
  have hB' : o153732 ((C.x - encoding_of_combined_input K (a 1)) ^ 2 + constOfNormLeOne j hj1 * (C.x -
      encoding_of_combined_input K (a 1)) * encoding_of_combined_input K (a 1) -
      (constOfNormLeOne v hv1 * (1 + encoding_of_combined_input K (a 1))) ^ 2) < o153732 (constOfNormLeOne v hv1 :
          nuUnitBall K (a 1)) ^ 2 := by
    rw [size_bounded_scalar]
    have e : (((C.x - encoding_of_combined_input K (a 1)) ^ 2 + constOfNormLeOne j hj1 * (C.x -
        encoding_of_combined_input K (a 1)) * encoding_of_combined_input K (a 1) -
        (constOfNormLeOne v hv1 * (1 + encoding_of_combined_input K (a 1))) ^ 2 : nuUnitBall K (a 1)) : F) =
        diffZeroOne a ^ 2 + algebraMap K F j * diffZeroOne a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [diffZeroOne, ← hx]; push_cast [constLift_coe, coe_T2]; all_goals ring
    exact (congrArg (nu2 K (a 1)) e).trans_lt (StrictLe.nu2 h2 (pow_pos (norm_pos_iff.2 v0) 2) hB)
  have hWeightAux4 : o153732 ((constOfNormLeOne v hv1 * (1 + encoding_of_combined_input K (a 1))) ^ 2 :
      nuUnitBall K (a 1)) ≤ o153732 (constOfNormLeOne v hv1 : nuUnitBall K (a 1)) ^ 2 := by
    rw [size_pow]; exact pow_le_pow_left₀ (val_nonneg2 _) (size_mul_le_left _ _) 2
  have hjNe : o153732 (constOfNormLeOne j hj1 : nuUnitBall K (a 1)) ≤ o153732 (constOfNormLeOne v hv1 :
      nuUnitBall K (a 1)) := by rw [size_bounded_scalar, size_bounded_scalar]; exact hj
  have widthBound : o153732 (C.z - 1) ≤ o153732 (constOfNormLeOne v hv1 : nuUnitBall K (a 1)) :=
      norm_le_of_quadratic_approx hjNe hWeightAux4 hA' (val_nonneg2 _)
  have hDiffLe : o153732 (C.x - encoding_of_combined_input K (a 1)) ≤ o153732 (constOfNormLeOne v hv1 : nuUnitBall K (a 1)) :=
    norm_le_of_quadratic_approx (f := C.x - encoding_of_combined_input K (a 1)) (c := constOfNormLeOne j hj1 *
        encoding_of_combined_input K (a 1)) (w := (constOfNormLeOne v hv1 * (1 + encoding_of_combined_input K (a 1))) ^ 2)
      ((size_mul_le_left _ _).trans hjNe) hWeightAux4 ((congrArg o153732 (by ring)).trans_lt hB') (val_nonneg2 _)
  have hCoeffLtOne : o153732 (constOfNormLeOne v hv1 : nuUnitBall K (a 1)) < 1 := by rw [size_bounded_scalar]; exact hWitness
  have ev_smul_action : ∀ (R : ReductionSystem K (a 1)) x, R.ρ x C.x = R.ρ x (encoding_of_combined_input K (a 1)) := fun R x =>
    sub_eq_zero.1 (by rw [← map_sub]; exact R.z (hDiffLe.trans_lt hCoeffLtOne) x)
  have hRhoEval3 : ∀ (R : ReductionSystem K (a 1)) x, R.ρ x C.z = 1 := fun R x => by
    have := R.z (widthBound.trans_lt hCoeffLtOne) x
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have hProductUnit : o153732 (C.x * encoding_of_combined_input K (a 1)) = 1 := by
    have := C.nu_mul_eq_of_residues_ne_zero (u := C.x * encoding_of_combined_input K (a 1)) (g := 1) (fun R x => by
      rw [map_mul, ev_smul_action]; exact mul_ne_zero (hT R x) (hT R x))
    rwa [mul_one, size_one4] at this
  have nz : o153732 C.z = 1 := by
    have := C.nu_mul_eq_of_residues_ne_zero (u := C.z) (g := 1) (fun R x => by rw [hRhoEval3]; exact one_ne_zero)
    rwa [mul_one, size_one4] at this
  have k1_2 : ‖k‖ ≤ 1 := by
    have b : nu2 K (a 1) (algebraMap K F k * (a 0 * a 1)) ≤ 1 := by
      have e : algebraMap K F k * (a 0 * a 1) =
          normalizedDigitCombo D a la 0 1 - (normalizedDigitCombo D a la 0 1 - algebraMap K F k * a 0 * a 1) := by ring
      rw [e]
      exact nu_sub_le_of_le (hR.1.le 0 1).2.chartBound5 ((h12.nu_le_max_of_le h2).trans (max_le (hvm.trans hWitness).le zero_le_one))
    rw [nu_algebra_map_mul] at b
    have e2 : nu2 K (a 1) (a 0 * a 1) = 1 := by rw [← hx]; exact hProductUnit
    rw [e2, mul_one] at b
    exact b
  have hkPrimeLe3 : ‖k'‖ ≤ 1 := by
    have b : nu2 K (a 1) (algebraMap K F k' * a 2) ≤ 1 := by
      have e : algebraMap K F k' * a 2 = normalizedDigitCombo D a la 2 3 - (normalizedDigitCombo D a la 2 3 -
          algebraMap K F k' * a 2) := by ring
      rw [e]
      exact nu_sub_le_of_le (hR.1.le 2 3).2.chartBound5 ((hThreeLtFour.nu_le_max_of_le h2).trans (max_le
          (hvm.trans hWitness).le zero_le_one))
    rw [nu_algebra_map_mul] at b
    have e2 : nu2 K (a 1) (a 2) = 1 := by rw [← hz]; exact nz
    rw [e2, mul_one] at b
    exact b
  have hXErrorLe : o153732 (encoding_of_combined_input K (a 1) * C.x' - C.x * C.t' - constOfNormLeOne k k1_2 *
      C.x * encoding_of_combined_input K (a 1)) ≤ m := by
    have e : ((encoding_of_combined_input K (a 1) * C.x' - C.x * C.t' - constOfNormLeOne k k1_2 * C.x *
        encoding_of_combined_input K (a 1) : nuUnitBall K (a 1)) : F) =
        normalizedDigitCombo D a la 0 1 - algebraMap K F k * a 0 * a 1 := by
      rw [← hProductEq6, ← hx]; push_cast [constLift_coe, coe_T2]; all_goals ring
    exact (congrArg (nu2 K (a 1)) e).trans_le ((h12.nu_le_max_of_le h2).trans (max_le le_rfl hm.le))
  have hZErrorLe : o153732 (C.z' - constOfNormLeOne k' hkPrimeLe3 * C.z) ≤ m := by
    have e : ((C.z' - constOfNormLeOne k' hkPrimeLe3 * C.z : nuUnitBall K (a 1)) : F) =
        normalizedDigitCombo D a la 2 3 - algebraMap K F k' * a 2 := by
      rw [← hz', ← hz]; push_cast [constLift_coe]; all_goals ring
    exact (congrArg (nu2 K (a 1)) e).trans_le ((hThreeLtFour.nu_le_max_of_le h2).trans (max_le le_rfl hm.le))
  obtain ⟨γ, hComm2, hγ⟩ := C.exists_p_approximation (bounded_scalar_is_constant v hv1) (bounded_scalar_is_constant j hj1)
      (bounded_scalar_is_constant k k1_2) (bounded_scalar_is_constant k' hkPrimeLe3)
    (ne_zero_of_size_pos (by rw [size_bounded_scalar]; exact norm_pos_iff.2 v0)) hjNe hm.le hA' hB' hXErrorLe hZErrorLe
  obtain ⟨hGammaNe, hGamma⟩ := hComm2
  refine ⟨hGammaNe + k - k', le_of_nu_le ?_⟩
  rw [size_bounded_scalar] at hγ
  have e : ((C.p - (γ + constOfNormLeOne k k1_2 - constOfNormLeOne k' hkPrimeLe3) * C.x * C.z : nuUnitBall K (a 1)) : F) =
      normalizedDigitCombo D a la 0 2 - algebraMap K F (hGammaNe + k - k') * a 0 * a 2 := by
    rw [← hp, ← hx, ← hz]; push_cast [constLift_coe, hGamma, map_add, map_sub]; all_goals ring
  rw [← e]
  exact hγ

end ArithmeticCore.GaussNorm
