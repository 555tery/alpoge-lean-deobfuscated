/- Reading edition
Uses homogeneity and grading cancellation to remove common zero-coordinate line and family
terms from a controlled approximation between compatible filtrations.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace ShiftCancellation

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

theorem compatibleAt_positivelyHomogeneous {N : Condition p m} (h : compatibleAt 1 0 N) : PositivelyHomogeneous
    (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using CoordinateSplitting.homogeneous_single_of_split (N' := ⊥) le bot_le 1
  · have line : toFamily2 (basisVector 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ toFamily2 (basisVector 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (CoordinateSplitting.isCompl_basisLine_hyp (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact CoordinateSplitting.homogeneous_single_of_split inf_le_left le_rfl 1

theorem coordGradingZero_cancels_of_over {x : Ω.F} (hx : X.Over {N | compatibleAt 1 0 N} x) : (X.coordGrading 0).CancelsOnSteps x := by
  have hIdentityCase := hx Ω (SubmoduleModel.Hom.id2 Ω.toSubmoduleModel) (FiniteRankModel.PreservesDim.id2 Ω)
      (X.coordGrading 0) fun N hN =>
    X.gradingOf_cancels_zeta hN.is_tame (compatibleAt_positivelyHomogeneous hN)
  have hIdApply : mapFilt (FiniteRankModel.PreservesDim.id2 Ω) x = x := Filtration2.ext rfl
  rwa [hIdApply] at hIdentityCase

theorem coordGradingZero_cancels_basisLine (k : ℕ) : (X.coordGrading 0).CancelsOnSteps (X.ζ (linearCombo (basisVector 0) k)) := by
  have hBotCase := CoordinateSplitting.homogeneous_single_of_split (p := p) (m := m) (N :=
      ⊥) bot_le (CoordinateSplitting.linePoint_le_span (basisVector 0) k) 1
  rw [bot_sup_eq] at hBotCase
  exact X.gradingOf_cancels_zeta (.inl (linePoint_fg _ _)) hBotCase

end ShiftCancellation

open ShiftCancellation in
theorem shift_cancellation : ShiftCancellation := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : Filtration2.IsOpposite (X.ζ (toFamily2 (basisVector 0))) (X.coordGrading 0).down2 :=
      X.coordGrading_up 0 ▸ (X.coordGrading 0).of_equiv2
  have hXCoordSpec := (X.coordGrading 0).of_equiv2.compatible_box (coordGradingZero_cancels_of_over hx)
      (coordGradingZero_cancels_basisLine k)
  have hYCoordSpec := (X.coordGrading 0).of_equiv2.compatible_box (coordGradingZero_cancels_of_over hy)
      (coordGradingZero_cancels_basisLine k)
  rw [X.coordGrading_up 0] at hXCoordSpec hYCoordSpec
  have hZSpec := h.field_point_ext_of_base_change hz hXCoordSpec hYCoordSpec
  have sup : (⊥ : Condition p m) ⊔ linearCombo (PrimeCoordinates.survives 1 0) k = linearCombo (basisVector 0) k := bot_sup_eq _
  rw [← sup] at hZSpec
  have hBotResult := TorusOrbits.controlled_approx_cancel_line (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy hZSpec
  simpa [X.additionLawsExistIff.bot, box_zero] using hBotResult

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
