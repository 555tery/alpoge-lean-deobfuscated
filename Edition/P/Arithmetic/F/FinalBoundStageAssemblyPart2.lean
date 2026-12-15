/- Reading edition
Shows holding-above properties propagate to more jump iterates, then combines all stage
estimates and monotonicity of matrix height bounds to prove the final and combined bounds
are computable growth functions.
-/

import P.Arithmetic.F.FinalBoundPropositions
import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.L.LiftedMatrixCoordinateEstimatesPart2
import P.Arithmetic.U.UniformBoundsFromLeadingChoices
import P.Arithmetic.D.DegreeShiftedMatrixHeightBounds
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.I.ImportedBaseBoundGrowth
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.E ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem holds_above_iterate_mono {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop} (hG : Good G) {k n : ℕ} (hk : k ≤ n)
    (h : HoldsAbove (jump2^[k] G) P) : HoldsAbove (jump2^[n] G) P := fun G' h' => h G' fun b => by
  have := hG.jump_iterate_mono k (n - k) b
  rw [Nat.add_sub_cancel' hk] at this
  exact this.trans (h' b)

theorem final_bound_of_stage_inputs (gate : ThreeJumpEffectiveConclusion) (height_bounds_of_growth_lift : FourJumpInputs) (all : SevenJumpCombinedHypothesis)
    (quot : EightJumpTwoVarietyStatement) (field : EightJumpBoxConsequence) (product : EightJumpAllDegreeTransfer) (next : EightJumpAuxiliaryEstimate)
    (hEtaleAux : EightJumpFieldGenusBound) (zero : EightJumpFieldEstimate) (forms2 : EightJumpReductionEstimate) (slot_optional_label_card_le : EightJumpSystemReduction)
    (homogenizeOn : EightJumpSystemBound) (root : EightJumpImplicitDerivativeHeight) (lang : EightJumpLangSumBound) (good : FinalBoundGrowth)
    (hRegular41 : FinalBoundComputable) (le : FinalBoundDominatesBase) : WeakExplicitBoundStatement := by
  refine ⟨good, hRegular41, fun G' hG' => ?_⟩
  obtain ⟨h₀, hc⟩ := baseBound_properties importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction
  have above : ∀ b, jump2^[8] (importedBaseBound importedConstantZero importedBlockSize) b ≤ G' b := fun b => (le b).trans (hG' b)
  generalize importedBaseBound importedConstantZero importedBlockSize = G at h₀ hc above
  have hApplyGp : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, HoldsAboveIteratedJump k P → k ≤ 8 → P G' := fun hP hk =>
    holds_above_iterate_mono h₀ hk (hP G h₀ hc) G' above
  exact ⟨hApplyGp height_bounds_of_growth_lift (by norm_num), hApplyGp all (by norm_num), hApplyGp quot le_rfl, hApplyGp field le_rfl, hApplyGp gate (by norm_num),
    hApplyGp product le_rfl, hApplyGp next le_rfl, hApplyGp hEtaleAux le_rfl, hApplyGp zero le_rfl, hApplyGp forms2 le_rfl, hApplyGp slot_optional_label_card_le le_rfl,
    hApplyGp homogenizeOn le_rfl, hApplyGp root le_rfl, hApplyGp lang le_rfl⟩

theorem height_reduction_of_monotone (mono : MatrixHeightBoundMonotonicity) : ShiftedBoundsOfSystemReduction := by
  intro blocks G G' hL quot slot_optional_label_card_le homogenizeOn d
  have hN := ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists.coordinate_estimate_of_lift blocks G G^[99] ⟨hL.1, fun _ => le_rfl⟩ quot slot_optional_label_card_le
    homogenizeOn
  exact mono d _ _ _ _ (fun n => hL.2 (n + d)) (fun n => hL.2 (n + d))
    (ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists.matrix_bounds_of_uniform_coordinates ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists.uniform_bounds_of_lead_bounds _ d
      (hL.1.iterate (by norm_num)) hN)

theorem combined_bound_of_stage_inputs (base : baseGrowthHypotheses) (hRegular41 : CombinedBoundComputable) (adjoin : TwoJumpBoundedRationalExtension)
    (pole : FourJumpAuxiliaryBound) (expTower : FourJumpCutoffBound) (all : NineJumpHeightBounds) (quot : TenJumpReductionInput)
    (field : TenJumpHeightConsequence) (auxiliaryValue2 : TenJumpReductionConclusion) (lang : TenJumpDiagonalLangBound) (alg_of_size_finite_card_le2 : OneJumpPreliminaryBound)
    (root : OneJumpAlgebraicRootSize) (minpoly : OneJumpAlgebraicEstimate) (transfer : OneJumpAuxiliaryEstimate) (kernel : OneJumpBoundedKernelVector)
    (relative : OneJumpRegularCoordinateRelation) (push : OneJumpSpecializedRelationTransfer) : StrongExplicitBoundStatement := by
  have hconst : strongAckermannBound = jump2^[10] ackermannStartingBound := rfl
  refine ⟨hconst ▸ base.1.jump_iterate_step_bounded 10, hRegular41, ?_⟩
  rw [hconst]
  have hA : ArithmeticStartingBounds ackermannStartingBound := base
  generalize ackermannStartingBound = A at hA
  intro G hG
  have hApplyG : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, HoldsAboveArithmeticJumps k P → k ≤ 10 → P G := fun hP hk =>
    holds_above_iterate_mono hA.1 hk (hP A hA) G hG
  have hInduct : ∀ {P : (ℕ → ℕ) → Prop}, HoldsAbove A P → P G := fun hP =>
    holds_above_iterate_mono (k := 0) hA.1 (Nat.zero_le 10) hP G hG
  exact ⟨hInduct hA.2.1, hInduct hA.2.2.1, hApplyG adjoin (by norm_num), hInduct hA.2.2.2, hApplyG pole (by norm_num),
    hApplyG expTower (by norm_num), hApplyG all (by norm_num), hApplyG quot le_rfl, hApplyG field le_rfl, hApplyG auxiliaryValue2 le_rfl,
    hApplyG (P := fun G => Lang2.NormalizedSpecializationHeightBound G G) lang le_rfl, hApplyG alg_of_size_finite_card_le2 (by norm_num), hApplyG root (by norm_num), hApplyG minpoly (by norm_num),
    hApplyG transfer (by norm_num), hApplyG kernel (by norm_num), hApplyG relative (by norm_num), hApplyG push (by norm_num)⟩

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
