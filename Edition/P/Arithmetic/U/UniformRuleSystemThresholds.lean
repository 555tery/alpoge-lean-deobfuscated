/- Reading edition
Defines explicit thresholds for rule systems and uses monotonicity of the combined
parameter bound to derive uniform estimates from auxiliary parameter hypotheses.
-/

import P.Arithmetic.U.UniformBoundFromArithmeticReductions
import P.Arithmetic.E.ExplicitUniformDimensionComparison
import P.Arithmetic.T.TupleWeightsAtMostOne
import P.Arithmetic.C.CombinedHeightBoundAssembly
import P.Arithmetic.R.RationalZeroPowerDivisibility
import P.Arithmetic.E.ExplicitLiftedConstraintThreshold
import P.Arithmetic.I.InfiniteDepthScalingLawAssemblyPart2
import P.Arithmetic.G.GaussianModelAndFrameSpreadReduction

namespace ArithmeticCore.E.InfiniteDepthScaling
def ruleSystemThreshold (a k : ℕ) : ℕ := liftedConstraintThreshold a (2 * k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * k ^ 4))
def uniformComparisonThreshold (k : ℕ) : ℕ := (ruleSystemThreshold (5 * k ^ 2) (ConstantTuple2.importedConstantSizeC k) + 1) * ConstantTuple2.importedConstantSizeC k
end ArithmeticCore.E.InfiniteDepthScaling

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MvPolynomial
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

open UniformDimensionBounds in
theorem exists_scaling_for_mass_comparison {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hNonzero : Nonempty ι)
    (hCoordinateDependence : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : CoordinateModels.InfiniteDepthScaling, s.A ≤ importedComparisonConstant (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ importedComparisonConstant (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W n) (σ : ℝ)
      (E : G.IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) → PrimeCoordinates.Uniform2 (fun ω α => E α ω) → importedComparisonConstant (a ^ 2) a k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ importedComparisonConstant (a ^ 2) a k * G.stageRelativeDimension s ζ E σ ∧ ∀ x x' : CoordinateModels.LatticeExpression (Constraint ι V), x.everyAtom (Constraint.withinBounds k) →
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
  have hCardLeSq : o097893 dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : CoordinateModels.WittPolynomials.CoordIndex dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hCoordinateDependence β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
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
  have hmono : (importedComparisonConstant (o097893 dep) n k : ℝ) ≤ importedComparisonConstant (a ^ 2) a k := by
    exact_mod_cast comparisonBound_mono _ _ _ _ _ _ hCardLeSq hn le_rfl
  refine ⟨⟨comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k), comparisonTolerance (o097893 dep) k, hA, hε0⟩, hAF.trans hmono, hEpsBound, ?_, ?_, ?_⟩
  · show comparisonTolerance (o097893 dep) k / comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (importedComparisonConstant (a ^ 2) a k : ℝ) * (comparisonTolerance (o097893 dep) k / comparisonHeight (o097893 dep) n (comparisonTolerance (o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hNumSpec.trans hmono).trans hσ
    obtain ⟨hl, hCoreRight⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hCoreRight⟩
    calc (1 : ℝ) ≤ importedComparisonConstant (o097893 dep) n k * (volumeLowerBound (o097893 dep) n (comparisonTolerance (o097893 dep) k) / 2) := hNumBound
      _ ≤ importedComparisonConstant (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

theorem combinedParameterBound_mono (M : ℕ) {n n' : ℕ} (h : n ≤ n') : combinedParameterBound M n ≤ combinedParameterBound M n' := by
  unfold combinedParameterBound parameterProductMaximum exponentialParameterOffset hEq7 hWMeasurable
  gcongr <;> norm_num

open LiftedConstraints in
theorem stage_estimate_of_dimension_bound (st : AuxiliaryParameterEstimates) {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m a : ℕ} {J : ℝ} (hH : satisfiesStageHypotheses T s m)
    (hn : T.n ≤ a) (hIndexJ : (liftedConstraintThreshold a m : ℝ) ≤ J) : rulePrimeRealization T s m (liftedConstraintThreshold a m) J := by
  have hQ : 0 < 100 * m ^ 3 := lt_of_lt_of_le (by norm_num) (stageHypotheses_bounds hH).2.2.1
  have hOneLePow : 1 ≤ combinedParameterBound 2000 a ^ 2 := Nat.one_le_pow _ _ (by unfold combinedParameterBound; omega)
  have mono : liftedConstraintThreshold T.n m ≤ liftedConstraintThreshold a m :=
    Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (combinedParameterBound_mono 2000 hn) 2))
  have hF : liftedModelPrimeRealization T s m (liftedConstraintThreshold a m) J := lifted_constraints_of_threshold G.bounded_plane_model_exists2 infinite_depth_scaling_laws st hH
    (Nat.pow_le_pow_right hQ (by omega)) (le_trans (Nat.cast_le.2 mono) hIndexJ)
  have hRuleInput := isWindowWeight.psi_bound_of_lower_bound isWindowWeight.psi_lower_bound_of_size
  have hRuleResult := derive_threshold_finite_index_bound hRuleInput fixed_scale_atom_bounds up_true_t_atom_bounds_and_support up_false_atom_bounds_and_support atomCount_up_le rule_K_atomCount_and_piece_bounds2 isWindowWeight.rule_component_bounds_of_wellFormed
  have hPl := derive_rule_piece_finite_index_bound hRuleInput hRuleResult up_false_atom_bounds_and_support up_true_t_atom_bounds_and_support atomCount_up_le rule_K_atomCount_and_piece_bounds2 isWindowWeight.rule_component_bounds_of_wellFormed isWindowWeight.rule_atoms_le_conclusion
  have hR : weightedRuleInequality := derive_weighted_rule_inequality hPl isWindowWeight.psi_lower_bound_of_size up_false_atom_bounds_and_support up_true_t_atom_bounds_and_support atomCount_up_le isWindowWeight.up_eval_le_max isWindowWeight.max_eval_le_digit_val rule_K_atomCount_and_piece_bounds2
    isWindowWeight.rule_component_bounds_of_wellFormed isWindowWeight.rule_atoms_le_conclusion
  have hWindowSpec : ruleRelativeApproximationBounds := isWindowWeight.derive_rule_relative_approximation eval_constraint_eq_mapped_lift infinite_depth_scaling_laws.cmFieldPropertiesProof rel_diff_le_of_val_bounds
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hIndexJ
  have hT := hH.wf
  intro M hM hLeJ
  obtain ⟨q, hq, hqBound12, hTwoLeQ2, hEvalY⟩ := hF M hM hLeJ
  have hJPos : 0 < J := scale_pos_of_prime_le q J hq hJNonneg hTwoLeQ2
  refine ⟨q, hq, hqBound12, hTwoLeQ2, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hEvalY y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hWitness36, hU, hProdNonneg, hEstimate57, hReductionBound⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hWitness36, hU, hProdNonneg, hEstimate57, fun y' hy' => ?_⟩
  have h0 := lifted_constraint_estimate_of_zero T _ J q y e p y' hT hV hy'
  have hrd := hWindowSpec T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hReductionBound y' hy')
  have hDimPos := rule_piece_height_ratio_bounds T _ J q y e hT hJPos hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hRApplied := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hGammaNonneg21, hWeightLe15, hlen, hLiftedConstraints⟩ := isWindowWeight.rule_component_bounds_of_wellFormed T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ∧ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have hDistConeLe := hDimPos r hr f hf
    have h2' := hLiftedConstraints f hf
    refine ⟨mul_nonneg hDistConeLe.1 h2'.1, ?_⟩
    have := mul_le_mul hDistConeLe.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hDefaultNonneg, hC⟩ := list_sum_bounds_of_length_le r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hDegreeBound⟩ := hrd r hr
  have ht := rule_inequality_perturbation r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' f.P))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hDegreeBound hRApplied
  have he := combined_rule_error_le_inv_m T.k m _ r.γ s.N hk hH.k hH.hOneLeMulN2 hDefaultNonneg hC hGammaNonneg21 hWeightLe15
  exact ht.trans (add_le_add le_rfl he)

open LiftedConstraints in
theorem rule_system_estimate_of_threshold (st : AuxiliaryParameterEstimates) {T : RuleSystem} {a : ℕ} (hT : T.WellFormed) (hτ : ∀ l, T.τ l ≤ 1)
    (hι : Fintype.card T.ι ≤ a) (hn : T.n ≤ a) : ruleSystemPrimeCriterion T (ruleSystemThreshold a T.k) (ruleSystemThreshold a T.k) := by
  have hk : 1 ≤ T.k := hT.card.2.2
  have hkSuccLe : T.k + 1 ≤ 20 * T.k ^ 4 := (comparison_stage_parameter_bounds T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hSNonneg, hsN, hOneLeRoot, hs⟩ := exists_scaling_for_mass_comparison T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, hMBound, hMNBound, hmN⟩ := comparison_stage_parameter_bounds T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hOneLeRoot
  intro J hIndexJ M hM hLeJ
  have hJ1 : ((liftedConstraintThreshold a (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hIndexJ
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have hLogHeightLe : ArithmeticCore.integerLogHeight M ≤ ((2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMBound) hJNonneg)
  obtain ⟨q, hq, hqBound12, hTwoLeQ2, hy⟩ := stage_estimate_of_dimension_bound st ⟨hT, hτ, hMBound, hMNBound, hSNonneg, hsN, hmN⟩ hn hJ1 M hM hLogHeightLe
  have hJPos : 0 < J := scale_pos_of_prime_le q J hq hJNonneg hTwoLeQ2
  refine ⟨q, hq, hqBound12, hTwoLeQ2, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hWitness36, hU, hProdNonneg, hEstimate57, hR⟩ := hy y e hV
  obtain ⟨hPrimeBound12, hCubeLe15, hkp, hDiff⟩ :=
    comparison_scale_and_prime_bounds T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hOneLeRoot hsN hProdNonneg hEstimate57
  refine ⟨p, hp, s.N * σ, hNotDvdProduct, hkp, hPrimeBound12, hCubeLe15, fun y' hy' => ?_⟩
  obtain ⟨hLocalBound, hLocalSpec⟩ := hs p W ζ σ E y' hWitness36 hU hDiff hEstimate57
  have hRBound := hR y' hy'
  have hDimPos := rule_piece_height_ratio_bounds T _ J q y e hT hJPos hV
  intro r hr
  obtain ⟨hS, hK, hWeightSpec, hGammaNonneg21, hWeightLe15, hlen, hLiftedConstraints⟩ := isWindowWeight.rule_component_bounds_of_wellFormed T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ∧ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have hDistConeLe := hDimPos r hr f hf
    have h2' := hLiftedConstraints f hf
    refine ⟨mul_nonneg hDistConeLe.1 h2'.1, ?_⟩
    have := mul_le_mul hDistConeLe.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hDefaultNonneg, hC⟩ := list_sum_bounds_of_length_le r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hMainIneq := comparison_rule_error_le_inv_k T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hLocalBound hDefaultNonneg hC hGammaNonneg21 hWeightLe15
  have hWeightPos : 0 < G.stageRelativeDimension s ζ E σ := by
    by_contra h
    push_neg at h
    have : (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.stageRelativeDimension s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hSizeOne2 : atomCount r.S = 1 := rfl
  have ht := isWindowWeight.weighted_ratio_error_bound r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' f.P))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S f.P)
    (fun f => ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (r.K T.o)))
    (ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.stageRelativeDimension s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hWeightPos (by positivity) (fun f hf => (hc f hf).1)
    (hLocalSpec _ _ hS hK (by rw [hSizeOne2]; omega))
    (fun f hf => ⟨hLocalSpec _ _ hS (hLiftedConstraints f hf).2.2.1 (by have := (hLiftedConstraints f hf).2.2.2.1; rw [hSizeOne2]; omega),
      hLocalSpec _ _ hS (hLiftedConstraints f hf).2.2.2.2 (by rw [hSizeOne2]; show 1 + 1 ≤ _; omega)⟩)
    (hRBound r hr)
  exact ht.trans (add_le_add le_rfl hMainIneq)

open ConstantTuple2 PositivelyHomogeneous in
theorem uniform_comparison_of_aux_estimates (st : AuxiliaryParameterEstimates) : uniformCoordinateVanishing uniformComparisonThreshold := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M hIndexJ hτ hLiftedConstraints hM hLeJ
  have hOneLeK : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := constraint_size_statement_holds constant_statement_holds ι κ φ n s k hι hκ hφ hn hnk hs
  have hOneLeScaled : 1 ≤ importedConstantSizeC k := le_trans hOneLeK hk.le
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hOneLeScaled) hIndexJ
  obtain ⟨x, hA, hG, -⟩ := weight_selection_statement_holds ι φ s k hι hφ hOneLeK hs g τ γ (fun j f => integerLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hLiftedConstraints j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le, by
      rw [div_le_iff₀ hJPos]; linarith [((hLiftedConstraints j hj).1 f).2.2.2]⟩, (hLiftedConstraints j hj).2.2.1, (hLiftedConstraints j hj).2.2.2⟩)
  have hM' : integerLogHeight M ≤ ((ruleSystem ι κ φ n s k x).k : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  have hJNonneg : ((ruleSystemThreshold (5 * k ^ 2) (ruleSystem ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ hIndexJ
    exact_mod_cast (show ruleSystemThreshold (5 * k ^ 2) (importedConstantSizeC k) ≤ uniformComparisonThreshold k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hOneLeScaled))
  have card : Fintype.card (AuxiliaryBounds ι κ φ s) ≤ 5 * k ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  obtain ⟨q, hq, hqBound12, hTwoLeQ2, hCardBound⟩ := rule_system_estimate_of_threshold st (hwf x) (tuple_weights_at_most_one ι κ φ n s k x hOneLeK) card
    (show n ≤ 5 * k ^ 2 by nlinarith) J hJNonneg M hM hM'
  refine ⟨q, hq, hqBound12, hTwoLeQ2, ?_⟩
  intro y e ρ hYSpec hρ hRhoAux
  obtain ⟨p, hp, N, hNotDvdProduct, hkp, hPrimeBound12, hCubeLe15, hPrimeSpec⟩ := hCardBound _ _
    (combined_height_bound2 integer_polynomial_eval_height_bound constant_statement_holds ι κ φ n s k hι hκ hφ hn hnk hs (ruleSystemThreshold (5 * k ^ 2) (importedConstantSizeC k)) J pl w g τ γ M q y e ρ x hIndexJ hτ
      (fun j hj => ⟨(hLiftedConstraints j hj).1, (hLiftedConstraints j hj).2.1⟩) hqBound12 hYSpec (fun i => (hρ i).1) hRhoAux hA)
  refine ⟨p, hp, hNotDvdProduct, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hNotDvdProduct (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hRepSpec⟩ := relations_pow_dvd_eval ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hRhoAux hz
  exact vanishing_statement_holds pre_finiteness_statement_holds translation_length_lower_bound translated_monotone_statement_holds finiteness_statement_holds (final_assembly_holds translated_monotone_statement_holds constant_statement_holds weighted_rule_statement_holds copied_substitution_weight_bounds substitution_statement_holds frobenius_power_statement_holds constant_tuple_expression_membership) hQPowBound2 constant_statement_holds ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (vertexInput (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => integerLogHeight (vertexCoordValue (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => integerLogHeight (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hRepSpec c⟩) (fun j _ f => by rw [totalDegree_X]; exact hOneLeK) hkp hPrimeBound12 hCubeLe15
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hPrimeSpec _ hrep) hA

end ArithmeticCore.E.InfiniteDepthScaling
