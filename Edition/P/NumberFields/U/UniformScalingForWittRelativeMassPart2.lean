/- Reading edition
Combines counting and total mass estimates to obtain bounded infinite-depth scaling
parameters giving relative mass approximation with error at most the scaled mass divided
by k.
-/

import P.NumberFields.W.WittLiftingResultsAssemblyPart2
import P.NumberFields.W.WittDualityAndLatticeComparisonReductionsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels
    AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate CMFieldProperties2 CMFieldProperties2.ScaledWittComparison

open E.UniformDimensionBounds in
theorem relative_mass_comparison_estimates : frameComparisonOfOrthogonalData :=
  have hTotal : weightedRegionGrowthBound := region_growth_of_simplex_growth simplex_volume_growth_bounds
  have count : weightedCountDimensionBound := weighted_count_of_region_growth hTotal
  have total : totalDimensionEstimate := total_dimension_of_period_count (period_count_of_simplex_growth simplex_volume_growth_bounds)
  have hBound : uniformBlockDimensionEstimate := block_dimension_of_total_and_codim total (codimension_of_inner_count
      (inner_count_of_simplex_growth simplex_volume_growth_bounds))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := witt_lifting_results
  frame_comparison_of_standard h₃ (standard_comparison_of_atom_models (assemble_translated_filtrations h₁ h₂
      h₃ h₄ exists_translated_duality_lift curve_image_le_translated_stage translated_stage_dimension_eq exists_lies_over)
    standard_frame_evaluation translated_constraint_evaluation constraint_plane_model_of_filtration
    (h₆ exists_general_position (h₅ hBound hTotal count) (growth_pair_bound_of_region_estimates hBound hTotal count)
        (offset_pair_bound_of_region_estimates hBound total count) hBound total))

theorem exists_scaling_for_mass_comparison {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hNonzero : Nonempty ι)
    (hCoordinateDependence : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : InfiniteDepthScaling, s.A ≤ E.UniformDimensionBounds.importedComparisonConstant (a ^ 2) a k ∧ s.ε ≤ 1 ∧
        s.N ≤ 1 ∧ 1 ≤ E.UniformDimensionBounds.importedComparisonConstant (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W n)
        (ξ : WittFrameCombination W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (w : G.IsPlaneNorm dep →
          A → ResidueClosureWittVectors p) {V : Type}
      (y : V → ι → ResidueClosureWittVectors p), AuxiliaryEstimates ζ ξ (σ ^ 2) l → Uniform2 (fun ω α =>
          Z α ω) → IsFrame2 (Matrix.of w) → E.UniformDimensionBounds.importedComparisonConstant (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.UniformDimensionBounds.importedComparisonConstant (a ^ 2) a k * scaledRelativeMass ξ Z w σ s ∧
          ∀ x x' : LatticeExpression (Constraint ι V), x.everyAtom (Constraint.withinBounds k) →
          x'.everyAtom (Constraint.withinBounds k) →
        atomCount x + atomCount x' ≤ k →
        |ValuedLattice.rel (evalScaledStage ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (evalScaledStage ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          scaledRelativeMass ξ Z w σ s * normalizedDimensionGain p dep (s.N * σ) y x x'| ≤ 1 / k * scaledRelativeMass ξ Z w σ s := by
  have hnum : E.UniformDimensionBounds.comparisonParameterBounds :=
      E.UniformDimensionBounds.parameter_bounds_of_tolerance E.UniformDimensionBounds.error_constant_and_tolerance_bounds
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNonzero
    exact le_trans (hCoordinateDependence l).1 (hCoordinateDependence l).2
  have : Nonempty (WittPolynomials.CoordIndex dep) := by
    obtain ⟨l⟩ := hNonzero
    exact ⟨⟨(l, 0), (hCoordinateDependence l).1⟩⟩
  have hb1 : 1 ≤ E.UniformDimensionBounds.o097893 dep := Fintype.card_pos
  have hCardLeSq : E.UniformDimensionBounds.o097893 dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittPolynomials.CoordIndex dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hCoordinateDependence β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.UniformDimensionBounds.o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hCoordLevelSuccLeN : ∀ β : WittPolynomials.CoordIndex dep, coordLevel dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hCoordinateDependence β.1.1).2
  obtain ⟨hε0, hToleranceBound, hErrorBound, hToleranceComparison⟩ :=
      E.UniformDimensionBounds.error_constant_and_tolerance_bounds.2 (E.UniformDimensionBounds.o097893 dep) k hk
  obtain ⟨hA1, hN, hAF, hParameterBound, hSigmaThresholdLe⟩ := hnum (E.UniformDimensionBounds.o097893 dep) n k hb1 hn1 hk
  obtain ⟨hA, hCoordBound, par⟩ := E.UniformDimensionBounds.hFix6 (WittPolynomials.CoordIndex dep) (coordLevel dep) n
    (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k) hε0 hErrorBound hn1 hCoordLevelSuccLeN
  have core := relative_mass_comparison_estimates dep n k hNonzero hCoordinateDependence hk
      (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k) hε0 hToleranceBound
      hErrorBound hToleranceComparison
    (E.UniformDimensionBounds.comparisonHeight (E.UniformDimensionBounds.o097893 dep) n
        (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k))
    (E.UniformDimensionBounds.comparisonRadius (E.UniformDimensionBounds.o097893 dep) n
        (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k))
    (E.UniformDimensionBounds.volumeLowerBound (E.UniformDimensionBounds.o097893 dep) n
        (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k))
    (E.UniformDimensionBounds.scaleThreshold (E.UniformDimensionBounds.o097893 dep) n
        (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k)) hA hCoordBound par
  have hmono : (E.UniformDimensionBounds.importedComparisonConstant (E.UniformDimensionBounds.o097893 dep) n k :
      ℝ) ≤ E.UniformDimensionBounds.importedComparisonConstant (a ^ 2) a k := by
    exact_mod_cast E.UniformDimensionBounds.comparisonBound_mono _ _ _ _ _ _ hCardLeSq hn le_rfl
  refine ⟨⟨E.UniformDimensionBounds.comparisonHeight (E.UniformDimensionBounds.o097893 dep) n
      (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k),
      E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k, hA, hε0⟩,
    hAF.trans hmono, hToleranceBound, ?_, ?_, ?_⟩
  · show E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k /
      E.UniformDimensionBounds.comparisonHeight (E.UniformDimensionBounds.o097893 dep) n
      (E.UniformDimensionBounds.comparisonTolerance (E.UniformDimensionBounds.o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.UniformDimensionBounds.importedComparisonConstant (a ^ 2) a k : ℝ) *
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
      _ ≤ E.UniformDimensionBounds.importedComparisonConstant (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end ArithmeticCore.NumberFields.ExplicitAbc
