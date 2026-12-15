/- Reading edition
Combines explicit exponent estimates and Frobenius data at a suitable scale to realize
rule primes and establish the reduction from scale to length.
-/

import P.Arithmetic.F.FrobeniusScaleParameterBounds
import P.Arithmetic.U.UniformRuleSystemThresholds
import P.Arithmetic.I.InfiniteDepthScalingConclusion

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.HasUniformCoordinateApproximation
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MvPolynomial E E.InfiniteDepthScaling E.PreliminaryApproximation
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem exists_edge_slope_lower_bound {Q J : ℝ} {K : ℕ} (hQ : 2 ≤ Q) (hK : 0 < K) (hProdLe4 : K ≤ Q ^ 6) (hIndexJ : Q ^ (200 * K) ≤ J) :
    ∃ t : ℝ, Q ^ 200 ≤ t ∧ t ^ K ≤ J ∧ Real.log J ≤ t := by
  have hQZero2 : 0 < Q := by linarith
  have hJ8 : 0 < J := (pow_pos hQZero2 _).trans_le hIndexJ
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hL : 200 * (K : ℝ) * Real.log Q ≤ Real.log J := by
    have := Real.log_le_log (pow_pos hQZero2 _) hIndexJ
    rw [Real.log_pow] at this
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x, Real.log J = K * (x + x) := ⟨Real.log J / K / 2, by field_simp; ring⟩
  have hQx : Q ^ 100 ≤ Real.exp x := by
    rw [← Real.exp_log (pow_pos hQZero2 100), Real.exp_le_exp, Real.log_pow]
    push_cast
    refine le_of_mul_le_mul_left ?_ K0
    linarith
  refine ⟨Real.exp (x + x), ?_, ?_, ?_⟩
  · rw [Real.exp_add, show 200 = 100 + 100 from rfl, pow_add]
    exact mul_le_mul hQx hQx (pow_pos hQZero2 _).le (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, ← hx, Real.exp_log hJ8]
  · have h₁ : 2 * (K : ℝ) ≤ Real.exp x :=
      calc 2 * (K : ℝ) ≤ Q * Q ^ 6 := mul_le_mul hQ hProdLe4 K0.le hQZero2.le
        _ = Q ^ 7 := by ring
        _ ≤ Q ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := hQx
    have h₂ : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
    rw [hx, Real.exp_add]
    calc (K : ℝ) * (x + x) = 2 * K * x := by ring
      _ ≤ 2 * K * Real.exp x := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

theorem scale_exponent_le_pow_six {n Q : ℕ} (hQ : 100 ≤ Q) (hn : n ≤ Q) : combinedLiftExponent n ≤ Q ^ 6 := by
  have q : 100 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ
  have hb : liftScaleExponent n ≤ 220 * (Q * Q) := by
    have h₁ : (108 * n + 72) * (n + 1) ≤ 109 * Q * (2 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : hWMeasurable 2000 n ≤ 20 * Q := by unfold hWMeasurable; omega
    have h₃ : 109 * Q * (2 * Q) = 218 * (Q * Q) := by ring
    unfold liftScaleExponent
    omega
  have hc : liftExponentMultiplier n ≤ 230 * Q := by unfold liftExponentMultiplier; omega
  have h₁ : liftScaleExponent n * liftExponentMultiplier n ≤ 50600 * (Q * Q * Q) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : Q * Q ≤ Q * Q * Q := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : 100 * 100 * 100 * (Q * Q * Q) ≤ Q ^ 6 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hQ hQ) hQ)).trans_eq (by ring)
  unfold combinedLiftExponent
  omega

theorem scale_exponent_mono {n a : ℕ} (h : n ≤ a) : combinedLiftExponent n ≤ combinedLiftExponent a := by
  unfold combinedLiftExponent liftExponentMultiplier liftScaleExponent hWMeasurable
  gcongr

theorem lifted_constraints_of_frobenius_data (hL : FrobeniusDataAtScale) {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m a : ℕ} {J : ℝ}
    (hyp : LiftedConstraints.satisfiesStageHypotheses T s m) (hn : T.n ≤ a) (hIndexJ : (poweredCubicBound a m : ℝ) ≤ J) :
    LiftedConstraints.liftedModelPrimeRealization T s m (poweredCubicBound a m) J := by
  obtain ⟨witness⟩ := G.bounded_plane_model_exists2
  obtain ⟨A⟩ := cone_input_of_imported_model witness
  obtain ⟨d⟩ := degreeTheory_nonempty A
  obtain ⟨-, n0, hQ, hNormEq2⟩ := stageHypotheses_bounds hyp
  have mono := scale_exponent_mono hn
  have k1_2 : 0 < combinedLiftExponent T.n := by unfold combinedLiftExponent; omega
  have low : (100 * m ^ 3) ^ (200 * combinedLiftExponent T.n) ≤ poweredCubicBound a m := Nat.pow_le_pow_right (by omega) (by omega)
  have ResidueVector : 10 ^ 6 * (hWMeasurable 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ hNormEq2
    have h₁ : hWMeasurable 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold hWMeasurable; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (hWMeasurable 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, hQLe2, hK, hlog⟩ := exists_edge_slope_lower_bound (Q := ((100 * m ^ 3 : ℕ) : ℝ)) (J := J)
    (by exact_mod_cast le_trans (by norm_num) hQ) k1_2
    ((Nat.cast_le.2 (scale_exponent_le_pow_six hQ hNormEq2)).trans_eq (Nat.cast_pow _ _))
    ((Nat.cast_pow _ _).symm.trans_le ((Nat.cast_le.2 low).trans hIndexJ))
  have hT : 10 ^ 6 * ((hWMeasurable 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ hQLe2
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 ResidueVector)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := slope_one_ingredients.chartSize infinite_depth_scaling_laws T.n _ _ _ _ J t (contains_special_linear_of_bounds hT hK hlog) hQ hNormEq2 hQLe2
  obtain ⟨S, num, hundred_le_lam, sizes⟩ := hL d (DegreeConstants.degree_estimates_two_thousand d) T.n J t _ n0 hT hK hlog s₁ s₂
  exact stage_constraints_of_preliminaries infinite_depth_scaling_laws slope_one_ingredients ⟨num, hundred_le_lam, hQ, n0, hNormEq2, hQLe2, sizes⟩ hyp
    (Nat.pow_le_pow_right (by omega) (by omega))

open LiftedConstraints in
theorem rule_prime_of_lifted_constraints {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m Q : ℕ} {J : ℝ} (hH : satisfiesStageHypotheses T s m) (hJNonneg : 0 ≤ J)
    (hF : liftedModelPrimeRealization T s m Q J) : rulePrimeRealization T s m Q J := by
  have hRuleInput := isWindowWeight.psi_bound_of_lower_bound isWindowWeight.psi_lower_bound_of_size
  have hRuleResult := derive_threshold_finite_index_bound hRuleInput fixed_scale_atom_bounds up_true_t_atom_bounds_and_support up_false_atom_bounds_and_support atomCount_up_le rule_K_atomCount_and_piece_bounds2 isWindowWeight.rule_component_bounds_of_wellFormed
  have hPl := derive_rule_piece_finite_index_bound hRuleInput hRuleResult up_false_atom_bounds_and_support up_true_t_atom_bounds_and_support atomCount_up_le rule_K_atomCount_and_piece_bounds2 isWindowWeight.rule_component_bounds_of_wellFormed isWindowWeight.rule_atoms_le_conclusion
  have hR : weightedRuleInequality := derive_weighted_rule_inequality hPl isWindowWeight.psi_lower_bound_of_size up_false_atom_bounds_and_support up_true_t_atom_bounds_and_support atomCount_up_le isWindowWeight.up_eval_le_max isWindowWeight.max_eval_le_digit_val rule_K_atomCount_and_piece_bounds2
    isWindowWeight.rule_component_bounds_of_wellFormed isWindowWeight.rule_atoms_le_conclusion
  have hWindowSpec : ruleRelativeApproximationBounds := isWindowWeight.derive_rule_relative_approximation eval_constraint_eq_mapped_lift infinite_depth_scaling_laws.cmFieldPropertiesProof rel_diff_le_of_val_bounds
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
theorem scale_to_length_reduction : scaleToLengthReduction := by
  intro hL T a hT hτ hι hn
  have hk : 1 ≤ T.k := hT.card.2.2
  have hkSuccLe : T.k + 1 ≤ 20 * T.k ^ 4 := (comparison_stage_parameter_bounds T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hSNonneg, hsN, hOneLeRoot, hs⟩ := exists_scaling_for_mass_comparison T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, hMBound, hMNBound, hmN⟩ := comparison_stage_parameter_bounds T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hOneLeRoot
  intro J hIndexJ M hM hLeJ
  have hJ1 : ((poweredCubicBound a (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hIndexJ
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have hLogHeightLe : ArithmeticCore.integerLogHeight M ≤ ((2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMBound) hJNonneg)
  obtain ⟨q, hq, hqBound12, hTwoLeQ2, hy⟩ := rule_prime_of_lifted_constraints ⟨hT, hτ, hMBound, hMNBound, hSNonneg, hsN, hmN⟩ hJNonneg
    (lifted_constraints_of_frobenius_data hL ⟨hT, hτ, hMBound, hMNBound, hSNonneg, hsN, hmN⟩ hn hJ1) M hM hLogHeightLe
  have hJPos : 0 < J := scale_pos_of_prime_le q J hq hJNonneg hTwoLeQ2
  refine ⟨q, hq, hqBound12, hTwoLeQ2, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hWitness36, hU, hProdNonneg, hEstimate57, hR⟩ := hy y e hV
  obtain ⟨hkLe, hNCubeLe, hkp, hDiff⟩ :=
    comparison_scale_and_prime_bounds T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hOneLeRoot hsN hProdNonneg hEstimate57
  refine ⟨p, hp, s.N * σ, hNotDvdProduct, hkp, hkLe, hNCubeLe, fun y' hy' => ?_⟩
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
  have hSizeOne : atomCount r.S = 1 := rfl
  have ht := isWindowWeight.weighted_ratio_error_bound r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' f.P))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S f.P)
    (fun f => ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (r.K T.o)))
    (ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.stageRelativeDimension s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hWeightPos (by positivity) (fun f hf => (hc f hf).1)
    (hLocalSpec _ _ hS hK (by rw [hSizeOne]; omega))
    (fun f hf => ⟨hLocalSpec _ _ hS (hLiftedConstraints f hf).2.2.1 (by have := (hLiftedConstraints f hf).2.2.2.1; rw [hSizeOne]; omega),
      hLocalSpec _ _ hS (hLiftedConstraints f hf).2.2.2.2 (by rw [hSizeOne]; show 1 + 1 ≤ _; omega)⟩)
    (hRBound r hr)
  exact ht.trans (add_le_add le_rfl hMainIneq)

end ArithmeticCore.HasUniformCoordinateApproximation
