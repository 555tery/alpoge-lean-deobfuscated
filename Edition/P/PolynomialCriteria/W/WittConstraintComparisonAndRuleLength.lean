/- Reading edition
Establishes a uniform approximation for relations between bounded constraint expressions
and uses Frobenius data at scale to derive the rule system length bound.
-/

import P.PolynomialCriteria.E.ExplicitPrimeSelectionRadicalCutoffs
import P.Arithmetic.F.FrobeniusScaleAndRuleRealization

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.AbcCriteria
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MvPolynomial E E.InfiniteDepthScaling
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

open UniformDimensionBounds in
theorem exists_uniform_constraint_comparison {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n b k : ℕ) (hNonzero : Nonempty ι)
    (hCoordinateDependence : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι * n ≤ b) (hk : 1 ≤ k) :
    ∃ s : CoordinateModels.InfiniteDepthScaling, s.A ≤ importedComparisonConstant b n k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ importedComparisonConstant b n k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W n) (σ : ℝ)
      (E : G.IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) → PrimeCoordinates.Uniform2 (fun ω α => E α ω) → importedComparisonConstant b n k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ importedComparisonConstant b n k * G.stageRelativeDimension s ζ E σ ∧ ∀ x x' : CoordinateModels.LatticeExpression (Constraint ι V), x.everyAtom (Constraint.withinBounds k) →
        x'.everyAtom (Constraint.withinBounds k) → atomCount x + atomCount x' ≤ k →
        |ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y x) (G.evalConstraintExpr s ζ E σ y x') - G.stageRelativeDimension s ζ E σ * relativeDimensionGain p dep (s.N * σ) y x x'| ≤
          1 / k * G.stageRelativeDimension s ζ E σ := by
  have hAllBounds : uniformRelativeDimensionEstimate := assemble_uniform_relative_dimension simplex_volume_growth_bounds exists_general_position period_count_of_simplex_growth inner_count_of_simplex_growth region_growth_of_simplex_growth weighted_count_of_region_growth total_dimension_of_period_count codimension_of_inner_count block_dimension_of_total_and_codim growth_pair_bound_of_region_estimates offset_pair_bound_of_region_estimates relative_bound_of_pair_estimates
  have hnum : comparisonParameterBounds := parameter_bounds_of_tolerance error_constant_and_tolerance_bounds
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNonzero
    exact le_trans (hCoordinateDependence l).1 (hCoordinateDependence l).2
  haveI : Nonempty (CoordinateModels.WittPolynomials.CoordIndex dep) := by
    obtain ⟨l⟩ := hNonzero
    exact ⟨⟨(l, 0), (hCoordinateDependence l).1⟩⟩
  have hb1 : 1 ≤ o097893 dep := Fintype.card_pos
  have hbAux3 : o097893 dep ≤ b := by
    have h := Fintype.card_le_of_injective
      (fun β : CoordinateModels.WittPolynomials.CoordIndex dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hCoordinateDependence β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans hι
  have hIndexSuccLeN : ∀ β : CoordinateModels.WittPolynomials.CoordIndex dep, CoordinateModels.AuxiliaryEstimate.coordLevel dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hCoordinateDependence β.1.1).2
  obtain ⟨hε0, hEpsBound, hDeltaBound, hTolBound⟩ := error_constant_and_tolerance_bounds.2 (o097893 dep) k hk
  obtain ⟨hDefaultNonneg, -⟩ := error_constant_and_tolerance_bounds.1 (o097893 dep) hb1
  obtain ⟨-, hN, hAF, hNumBound, hNumSpec⟩ := hnum (o097893 dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k) := (hnum (o097893 dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hBlockStructure, par⟩ := hFix6 (CoordinateModels.WittPolynomials.CoordIndex dep) (CoordinateModels.AuxiliaryEstimate.coordLevel dep) n
    (comparisonTolerance (o097893 dep) k) hε0 hDeltaBound hn1 hIndexSuccLeN
  have core := stage_approximation_of_orthogonal G.scale_eval_compat_holds dep n k hNonzero hCoordinateDependence hk (errorConstant (o097893 dep)) (comparisonTolerance (o097893 dep) k) hε0 hDefaultNonneg (hAllBounds dep) hEpsBound hDeltaBound hTolBound
    (comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k)) (comparisonRadius (o097893 dep) n (comparisonTolerance (o097893 dep) k))
    (volumeLowerBound (o097893 dep) n (comparisonTolerance (o097893 dep) k)) (scaleThreshold (o097893 dep) n (comparisonTolerance (o097893 dep) k)) hA hBlockStructure par
  have hmono : (importedComparisonConstant (o097893 dep) n k : ℝ) ≤ importedComparisonConstant b n k := by
    exact_mod_cast comparisonBound_mono _ _ _ _ _ _ hbAux3 le_rfl le_rfl
  refine ⟨⟨comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k), comparisonTolerance (o097893 dep) k, hA, hε0⟩, hAF.trans hmono, hEpsBound, ?_, ?_, ?_⟩
  · show comparisonTolerance (o097893 dep) k / comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (importedComparisonConstant b n k : ℝ) * (comparisonTolerance (o097893 dep) k / comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hNumSpec.trans hmono).trans hσ
    obtain ⟨hl, hCoreRight⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hCoreRight⟩
    calc (1 : ℝ) ≤ importedComparisonConstant (o097893 dep) n k * (volumeLowerBound (o097893 dep) n (comparisonTolerance (o097893 dep) k) / 2) := hNumBound
      _ ≤ importedComparisonConstant b n k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

open LiftedConstraints in
theorem scale_to_length_reduction : scaleToLengthReduction := by
  intro hL T b hT hτ hι
  have hk : 1 ≤ T.k := hT.card.2.2
  have hkSuccLe : T.k + 1 ≤ 20 * T.k ^ 4 := (comparison_stage_parameter_bounds T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hEpsProductBound, hsN, hOneLeRoot, hs⟩ := exists_uniform_constraint_comparison T.dep T.n b (20 * T.k ^ 4) hT.ne hT.dep hι (by omega)
  obtain ⟨-, hkm2, hBetaPos2, hmN⟩ := comparison_stage_parameter_bounds T.k (UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hOneLeRoot
  intro J hIndexJ M hM hLeJ
  have hJ1 : ((HasUniformCoordinateApproximation.poweredCubicBound T.n (2 * T.k * UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hIndexJ
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have hMLe3 : ArithmeticCore.integerLogHeight M ≤ ((2 * T.k * UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm2) hJNonneg)
  obtain ⟨q, hq, hMBound3, hTwoLe7, hy⟩ := HasUniformCoordinateApproximation.rule_prime_of_lifted_constraints ⟨hT, hτ, hkm2, hBetaPos2, hEpsProductBound, hsN, hmN⟩ hJNonneg
    (HasUniformCoordinateApproximation.lifted_constraints_of_frobenius_data hL ⟨hT, hτ, hkm2, hBetaPos2, hEpsProductBound, hsN, hmN⟩ le_rfl hJ1) M hM hMLe3
  have hJPos : 0 < J := scale_pos_of_prime_le q J hq hJNonneg hTwoLe7
  refine ⟨q, hq, hMBound3, hTwoLe7, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hExistsE, hU, hProdNonneg, hSigmaMem, hR⟩ := hy y e hV
  obtain ⟨hkLe, hNCubeLe, hkp, hDiff10⟩ :=
    comparison_scale_and_prime_bounds T.k (UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4)) p s.N σ hk rfl hOneLeRoot hsN hProdNonneg hSigmaMem
  refine ⟨p, hp, s.N * σ, hNotDvdProduct, hkp, hkLe, hNCubeLe, fun y' hy' => ?_⟩
  obtain ⟨hLocalBound, hLocalSpec⟩ := hs p W ζ σ E y' hExistsE hU hDiff10 hSigmaMem
  have hRBound := hR y' hy'
  have hDeg5 := rule_piece_height_ratio_bounds T _ J q y e hT hJPos hV
  intro r hr
  obtain ⟨hS, hK, hWeightSpec, hGamma, hGammaBound, hlen, hLabelBound⟩ := isWindowWeight.rule_component_bounds_of_wellFormed T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ∧ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have hFactorEstimate := hDeg5 r hr f hf
    have h2' := hLabelBound f hf
    refine ⟨mul_nonneg hFactorEstimate.1 h2'.1, ?_⟩
    have := mul_le_mul hFactorEstimate.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hDefaultNonneg, hC⟩ := list_sum_bounds_of_length_le r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hSumLe := comparison_rule_error_le_inv_k T.k (UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4)) _ r.γ _ hk rfl hLocalBound hDefaultNonneg hC hGamma hGammaBound
  have hWeightPos : 0 < G.stageRelativeDimension s ζ E σ := by
    by_contra h
    push_neg at h
    have : (UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4) : ℝ) * G.stageRelativeDimension s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hSizeOne : atomCount r.S = 1 := rfl
  have ht := isWindowWeight.weighted_ratio_error_bound r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' f.P))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S f.P)
    (fun f => ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (r.K T.o)))
    (ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.stageRelativeDimension s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * UniformDimensionBounds.importedComparisonConstant b T.n (20 * T.k ^ 4) : ℕ) : ℝ)) hWeightPos (by positivity) (fun f hf => (hc f hf).1)
    (hLocalSpec _ _ hS hK (by rw [hSizeOne]; omega))
    (fun f hf => ⟨hLocalSpec _ _ hS (hLabelBound f hf).2.2.1 (by have := (hLabelBound f hf).2.2.2.1; rw [hSizeOne]; omega),
      hLocalSpec _ _ hS (hLabelBound f hf).2.2.2.2 (by rw [hSizeOne]; show 1 + 1 ≤ _; omega)⟩)
    (hRBound r hr)
  exact ht.trans (add_le_add le_rfl hSumLe)

end ArithmeticCore.AbcCriteria
