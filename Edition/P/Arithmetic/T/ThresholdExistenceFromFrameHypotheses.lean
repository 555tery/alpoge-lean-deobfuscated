/- Reading edition
Reduces threshold existence to a condition on each admissible instance by contradiction
and supplies two sufficient combinations of frame spread and lattice realization
hypotheses.
-/

import P.Arithmetic.D.DimensionComparisonAndRuleTransfer

noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

theorem thresholds_of_instance_condition (h : ∀ T : RuleSystem, T.WellFormed → SequenceHasSuitablePrime T) : gradeExposedConj := by
  intro T hT
  by_contra hNonzero
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ),
      ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ integerLogHeight M ≤ T.k * J ∧ ¬ HasSuitablePrime T J y M := by
    intro i
    have hi : ¬ T.IsGradeExposed i i := fun hh => hNonzero ⟨i, i, hh⟩
    simp only [RuleSystem.IsGradeExposed, not_forall, exists_prop] at hi
    obtain ⟨J, hJ, y, hy, M, hM, hMSpec, hc⟩ := hi
    exact ⟨J, y, M, hJ, hy, hM, hMSpec, hc⟩
  choose J y M hJ using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(hJ i).1, (hJ i).2.1, (hJ i).2.2.1, (hJ i).2.2.2.1⟩
  exact (hJ i).2.2.2.2 hi

theorem thresholds_of_lattice_inputs (hD : StageDimensionComparison CoordinateModels.frameSpreadPredicate) (hL : InfiniteDepthModelExistence CoordinateModels.frameSpreadPredicate) (hA : LimitComparisonOfStageComparison CoordinateModels.frameSpreadPredicate)
    (hR : RuleEvaluationBound CoordinateModels.frameSpreadPredicate) (hB : RuleTransferOfLatticeEstimates CoordinateModels.frameSpreadPredicate) : gradeExposedConj :=
  thresholds_of_instance_condition (hB hL (hA hD) hR)

theorem thresholds_of_adapted_frame_inputs (hP : ∀ R : GrowthScale, 0 < R.n → Nonempty (CoordinateModels.IsAdapted2 CoordinateModels.frameSpreadPredicate R))
    (hD : StageDimensionComparison CoordinateModels.frameSpreadPredicate) (hW : ModelExistenceOfAdapted CoordinateModels.frameSpreadPredicate) (hA : LimitComparisonOfStageComparison CoordinateModels.frameSpreadPredicate)
    (hR : RuleEvaluationBound CoordinateModels.frameSpreadPredicate) (hB : RuleTransferOfLatticeEstimates CoordinateModels.frameSpreadPredicate) : gradeExposedConj :=
  thresholds_of_lattice_inputs hD (hW hP) hA hR hB

end ArithmeticCore.G
