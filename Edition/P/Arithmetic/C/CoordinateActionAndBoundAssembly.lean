/- Reading edition
Proves monotonicity in an upper bound and composition of coordinate actions, then combines
these with supplied hypotheses to establish the full collection of coordinate laws.
-/

import P.Arithmetic.W.WittCoordinateLaws

open MeasureTheory
noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

theorem coordinate_bound_mono2 : profileErrorMonotonicity := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩

theorem coordinate_multiplier_of_linear_map (hAddRelation : profileBoundedCoordinateShift) : profileCoordinateShear := by
  intro σ _ _ Z z π h α γ hGammaCondition χ
  have key := hAddRelation Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hGammaCondition.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v hVMem => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hVMem γ) (abs_nonneg _))
  have e1 : transvectionElem Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [transvectionElem]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key

theorem coordinate_action_mul : renameFamilyComposition := by
  intro σ g g' Z
  rfl

theorem assemble_witt_coordinate_laws (h1 : profileRestriction) (h2 : profileMarginal) (h3 : profileRenaming) (h4 : profileTransferByDisagreement) (h5 : disagreementUnderFunctions)
    (h6 : sizedTailBound)
    (h7 : profileBoundedCoordinateShift) (hMulLe33 : freshProductFamilyExistence) (hGrowth : profileExtensionByShiftedFamily) (hPowerLowerBound : disagreementRenaming) (hEleven : finiteSupportRenamingCoupling)
    (h12 : localRenamingCoupling)
    (h13 : centeredCoordinateCoupling) (hFour : profileToUniformResidues) (hPowerBound13 : modApproxExistence) (hSixteenLe : modApproxWithFreshSupport) (hNumericalBound : modApproxTransferByDisagreement)
    (hPow18 : modApproxRenaming)
    (hPow19 : modApproxSurjectiveAdditiveMap) (hPow20 : modApproxCoordinateUpdate) (h21 : modApproxCoordinateUpdateInverse) (hPowTwentyTwo : modApproxDifferenceEntropyBound) (h23 : disagreementSymmetry) (hTwentyFour : disagreementTriangle)
    (hPow25 : ModularApproximationMonotonicity)
    (hCoordBound13 : modApproxRestriction) (hFinal29 : commonProfileRenamingCoupling) : wittCoordinateLaws :=
  ⟨h1, h2, h3, h4, h5, h6, h7, hMulLe33, hGrowth, hPowerLowerBound, coordinate_action_mul, hEleven, h12, h13, hFour, hPowerBound13, hSixteenLe, hNumericalBound, hPow18,
      hPow19, hPow20, h21, hPowTwentyTwo, h23, hTwentyFour,
    hPow25, hCoordBound13, coordinate_bound_mono2, coordinate_multiplier_of_linear_map h7, hFinal29⟩

end ArithmeticCore.E
