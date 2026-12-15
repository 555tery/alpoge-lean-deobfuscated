/- Reading edition
Combines simplex growth, general position and paired dimension estimates to establish
uniform relative comparison, then incorporates orthogonal approximation and explicit
parameter bounds.
-/

import P.Arithmetic.U.UniformComparisonBoundCriteriaPart2

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)

theorem assemble_uniform_relative_dimension (h1 : simplexGrowthStatement) (h2 : generalPositionStatement) (h3 : periodCountFromSimplexGrowth) (h4 : innerCountFromSimplexGrowth) (h5 : regionGrowthFromSimplexGrowth) (h6 : weightedCountFromRegionGrowth)
    (h7 : totalDimensionFromPeriodCount) (hMulLe33 : codimensionFromInnerCount) (hBlockDim : blockDimensionFromTotalAndCodim) (hPowerLowerBound : growthPairFromRegionEstimates) (hTopLeftEqOne : offsetPairFromDimensionEstimates) (h12 : relativeDimensionFromPairEstimates) : uniformRelativeDimensionEstimate := by
  have hBase : simplexVolumeGrowthBounds := h1
  have hPeriod : periodPointCountBounds := h3 hBase
  have cl : innerPeriodPointCountBound := h4 hBase
  have la : weightedRegionGrowthBound := h5 hBase
  have cn : weightedCountDimensionBound := h6 la
  have tot : totalDimensionEstimate := h7 hPeriod
  have hDerived : liftedSpanCodimensionBound := hMulLe33 cl
  have hTotal : uniformBlockDimensionEstimate := hBlockDim tot hDerived
  have lt : growthPairDistanceBound := hPowerLowerBound hTotal la cn
  have lc : offsetPairDistanceBound := hTopLeftEqOne hTotal tot cn
  have gen : generalPositionExistence := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @hTotal @tot dep

theorem assemble_uniform_dimension_bounds (h0 : G.ScaleEvalCompatibility) (h1 : simplexGrowthStatement) (h2 : generalPositionStatement) (h3 : periodCountFromSimplexGrowth) (h4 : innerCountFromSimplexGrowth) (h5 : regionGrowthFromSimplexGrowth) (h6 : weightedCountFromRegionGrowth)
    (h7 : totalDimensionFromPeriodCount) (hMulLe33 : codimensionFromInnerCount) (hBlockDim : blockDimensionFromTotalAndCodim) (hPowerLowerBound : growthPairFromRegionEstimates) (hTopLeftEqOne : offsetPairFromDimensionEstimates) (h12 : relativeDimensionFromPairEstimates) (h13 : orthogonalParameterExistence)
    (hOrthogonal8 : orthogonalToStageApproximation) (hErrorBounds : errorConstantAndToleranceBounds) (hTolerance : toleranceToParameterBounds) (hMonotone4 : comparisonBoundMonotone) (hFinal38 : diagonalComparisonBoundComputable) : ArithmeticCore.E.computableMonotoneComparison := by
  have hCombined : uniformRelativeDimensionEstimate := assemble_uniform_relative_dimension h1 h2 h3 h4 h5 h6 h7 hMulLe33 hBlockDim hPowerLowerBound hTopLeftEqOne h12
  have hnum : comparisonParameterBounds := hTolerance hErrorBounds
  refine ⟨importedComparisonConstantDiagonal, hFinal38, fun a c hac => hMonotone4 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k hIotaNonempty hDep hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hIotaNonempty) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hIotaNonempty
    exact le_trans (hDep l).1 (hDep l).2
  haveI : Nonempty (CoordinateModels.WittPolynomials.CoordIndex dep) := by
    obtain ⟨l⟩ := hIotaNonempty
    exact ⟨⟨(l, 0), (hDep l).1⟩⟩
  have hb1 : 1 ≤ o097893 dep := Fintype.card_pos
  have hDepCountLeSq : o097893 dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : CoordinateModels.WittPolynomials.CoordIndex dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDep β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hIndexSuccLeN : ∀ β : CoordinateModels.WittPolynomials.CoordIndex dep, CoordinateModels.AuxiliaryEstimate.coordLevel dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDep β.1.1).2
  obtain ⟨hε0, hEpsilonBound, hPowerBound, hPowerSpec⟩ := hErrorBounds.2 (o097893 dep) k hk
  obtain ⟨hCountBound, -⟩ := hErrorBounds.1 (o097893 dep) hb1
  obtain ⟨-, hN, hAF, hNumBound, hNumSpec⟩ := hnum (o097893 dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k) := (hnum (o097893 dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hIndexSpec, par⟩ := h13 (CoordinateModels.WittPolynomials.CoordIndex dep) (CoordinateModels.AuxiliaryEstimate.coordLevel dep) n
    (comparisonTolerance (o097893 dep) k) hε0 hPowerBound hn1 hIndexSuccLeN
  have core := hOrthogonal8 h0 dep n k hIotaNonempty hDep hk (errorConstant (o097893 dep)) (comparisonTolerance (o097893 dep) k) hε0 hCountBound (hCombined dep) hEpsilonBound hPowerBound hPowerSpec
    (comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k)) (comparisonRadius (o097893 dep) n (comparisonTolerance (o097893 dep) k))
    (volumeLowerBound (o097893 dep) n (comparisonTolerance (o097893 dep) k)) (scaleThreshold (o097893 dep) n (comparisonTolerance (o097893 dep) k)) hA hIndexSpec par
  have hmono : (importedComparisonConstant (o097893 dep) n k : ℝ) ≤ importedComparisonConstantDiagonal k := by
    exact_mod_cast hMonotone4 _ _ _ _ _ _ hDepCountLeSq hn le_rfl
  refine ⟨⟨comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k), comparisonTolerance (o097893 dep) k, hA, hε0⟩, hAF.trans hmono, hEpsilonBound, ?_, ?_, ?_⟩
  · show comparisonTolerance (o097893 dep) k / comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (importedComparisonConstantDiagonal k : ℝ) * (comparisonTolerance (o097893 dep) k / comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hNumSpec.trans hmono).trans hσ
    obtain ⟨hl, hCoreRight⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hCoreRight⟩
    calc (1 : ℝ) ≤ importedComparisonConstant (o097893 dep) n k * (volumeLowerBound (o097893 dep) n (comparisonTolerance (o097893 dep) k) / 2) := hNumBound
      _ ≤ importedComparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end ArithmeticCore.E.UniformDimensionBounds
