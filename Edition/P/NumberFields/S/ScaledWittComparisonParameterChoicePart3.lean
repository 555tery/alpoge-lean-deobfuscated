/- Reading edition
Uses parameter bounds obtained from a tolerance to derive the scaled Witt comparison bound
with the specified diagonal comparison constant.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart3
import P.Arithmetic.E.ExplicitComparisonBoundArithmeticPart2
import P.Arithmetic.E.ExplicitToleranceParameterBoundsPart2
import P.Arithmetic.S.ScaledOrthogonalParameterConstruction

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels
    AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields

theorem scaled_comparison_of_frame_bound : scaledComparisonOfFrameComparison := by
  intro hCore ι _ _ dep n k hKCondition hDepthCondition hι hn
  have hnum : E.UniformDimensionBounds.comparisonParameterBounds :=
      E.UniformDimensionBounds.parameter_bounds_of_tolerance E.UniformDimensionBounds.error_constant_and_tolerance_bounds
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hKCondition) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hKCondition
    exact le_trans (hDepthCondition l).1 (hDepthCondition l).2
  have : Nonempty (WittPolynomials.CoordIndex dep) := by
    obtain ⟨l⟩ := hKCondition
    exact ⟨⟨(l, 0), (hDepthCondition l).1⟩⟩
  have hb1 : 1 ≤ E.UniformDimensionBounds.o097893 dep := Fintype.card_pos
  have hDimensionLeKSq : E.UniformDimensionBounds.o097893 dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittPolynomials.CoordIndex dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepthCondition β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.UniformDimensionBounds.o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hCoordLevelSuccLeN : ∀ β : WittPolynomials.CoordIndex dep, coordLevel dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepthCondition β.1.1).2
  obtain ⟨hε0, hToleranceBound, hErrorBound, hToleranceComparison⟩ :=
      E.UniformDimensionBounds.error_constant_and_tolerance_bounds.2 (E.UniformDimensionBounds.o097893 dep) k hk
  obtain ⟨hA1, hN, hAF, hParameterBound, hSigmaThresholdLe⟩ := hnum (E.UniformDimensionBounds.o097893 dep) n k hb1 hn1 hk
  obtain ⟨hA, hCoordBound, par⟩ := E.UniformDimensionBounds.hFix6 (WittPolynomials.CoordIndex dep) (coordLevel dep) n
    (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k) hε0 hErrorBound hn1 hCoordLevelSuccLeN
  have core := hCore dep n k hKCondition hDepthCondition hk (E.UniformDimensionBounds.comparisonTolerance
      (E.UniformDimensionBounds.o097893 dep) k) hε0 hToleranceBound hErrorBound hToleranceComparison
    (E.UniformDimensionBounds.comparisonHeight (E.UniformDimensionBounds.o097893 dep) n
        (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k))
    (E.UniformDimensionBounds.comparisonRadius (E.UniformDimensionBounds.o097893 dep) n
        (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k))
    (E.UniformDimensionBounds.volumeLowerBound (E.UniformDimensionBounds.o097893 dep) n
        (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k))
    (E.UniformDimensionBounds.scaleThreshold (E.UniformDimensionBounds.o097893 dep) n
        (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k)) hA hCoordBound par
  have hmono : (E.UniformDimensionBounds.importedComparisonConstant (E.UniformDimensionBounds.o097893 dep) n k :
      ℝ) ≤ E.UniformDimensionBounds.importedComparisonConstantDiagonal k := by
    exact_mod_cast E.UniformDimensionBounds.comparisonBound_mono _ _ _ _ _ _ hDimensionLeKSq hn le_rfl
  refine ⟨⟨E.UniformDimensionBounds.comparisonHeight (E.UniformDimensionBounds.o097893 dep) n
      (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k),
      E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k, hA, hε0⟩,
    hAF.trans hmono, hToleranceBound, ?_, ?_, ?_⟩
  · show E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k /
      E.UniformDimensionBounds.comparisonHeight (E.UniformDimensionBounds.o097893 dep) n
      (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.UniformDimensionBounds.importedComparisonConstantDiagonal k : ℝ) *
      (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k /
          E.UniformDimensionBounds.comparisonHeight (E.UniformDimensionBounds.o097893 dep) n
          (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hCoreConclusion⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hSigmaThresholdLe.trans hmono).trans hσ) hp
    refine ⟨?_, hCoreConclusion⟩
    calc (1 : ℝ) ≤ E.UniformDimensionBounds.importedComparisonConstant (E.UniformDimensionBounds.o097893 dep) n k *
          (E.UniformDimensionBounds.volumeLowerBound (E.UniformDimensionBounds.o097893 dep) n
              (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k) / 2) :=
              hParameterBound
      _ ≤ E.UniformDimensionBounds.importedComparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
