/- Reading edition
Splits constraints into constant and translated cases and uses their evaluation identities
and filtration data to establish the corresponding plane model pairs.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart2
import P.Arithmetic.S.ScaleEvaluationAndResidueReduction

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel)

theorem constraint_plane_model_of_filtration : constraintPlaneModelReduction := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok hEstimate D m h s σ k V y a haSpec hM hC hDepthPos hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (coordinatesOverSlots dep T).Nonempty := ⟨⟨(i, 0), (hDepthPos i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, translatedStage ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (hDepthPos i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (hDepthPos i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.mapConstraint, (haSpec dep p W n ζ ξ κ l E hC d.exists_uniform_multiplier_of_lifts σ s).2.2.2 ω γ]
    exact G.ScaleEvaluation.eval_weight_constraint d ⟨⟨(i, 0), (hDepthPos i).1⟩⟩ hA hN hΔ ω γ

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
