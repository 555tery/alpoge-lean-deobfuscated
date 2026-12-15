/- Reading edition
Derives the scale to length reduction for the construction associated with two natural
number functions satisfying the prescribed hypotheses.
-/

import P.NumberFields.A.ApproximateRulesFromValuationControlPart3
import P.NumberFields.I.InverseFrobeniusTwistsOfWittMapsPart3
import P.NumberFields.N.NormalizedLogNormBoundsPart3
import P.Arithmetic.C.ComparisonToRuleParameterBoundsPart2
import P.Arithmetic.W.WeightedSumScalingErrorPart2

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory ArithmeticCore.E ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem combined_rule_system_reduction : CombinedRuleSystemReduction := by
  intro D P hD hP F _ _ T J hScale hJSpec hτ hMono
  have hk : 1 ≤ T.k := hScale.card.2.2
  have hkSuccLe : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, hsBound, hsN, hsDeg, hs⟩ := hD T.dep T.n k' hScale.ne hScale.dep
    (by have := hScale.card.1; omega) (by have := hScale.card.2.1; omega)
  obtain ⟨-, hKLeM, hAuxBound, hmN⟩ := comparison_stage_parameter_bounds T.k (D k') m s.A s.N hk rfl hsA hsN hsDeg
  have hH : satisfiesStageHypotheses T s m := ⟨hScale, hτ, hKLeM, hAuxBound, hsBound, hsN, hmN⟩
  intro M hM hLogNormLeKJ
  have hJNonneg : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((log_norm_nonneg M).trans hLogNormLeKJ) (by exact_mod_cast hk)
  have hLogNormLeMJ : logNorm2 M ≤ (m : ℝ) * J :=
    hLogNormLeKJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKLeM) hJNonneg)
  obtain ⟨q, hq, hQBound, hy⟩ := hP F T s m J hH hJSpec hMono M hM hLogNormLeMJ
  have hJPos : 0 < J := scale_pos_of_prime_le q J hq hJNonneg hQBound
  refine ⟨q, hq, hQBound, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, hPrimeCondition, hSampleInput, hU, hFApplied, hProdNonneg, hSigmaMem,
    hR⟩ := hy y e hV
  obtain ⟨hKBound, hPBound, hkp, hSampleBound⟩ := comparison_scale_and_prime_bounds T.k (D k') m p s.N σ hk rfl hsDeg hsN hProdNonneg hSigmaMem
  refine ⟨p, hp, inverseFrobeniusTwist p T.n τ, s.N * σ, hpq, is_unit_inverse_frobenius_twist hPrimeCondition, hkp, hKBound, hPBound,
    fun y' hy' => ?_⟩
  have hScaledFrobeniusEq : ∀ v l', (q : ResidueClosureWittVectors p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    recover_value_from_twist (hScale.dep l').1 (hScale.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have hFrobeniusAtOrigin : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hScaledFrobeniusEq T.o l'
    rw [hV.zero, hV.small T.o hScale.zero] at h
    simpa using h
  have hDepthOne := normalized_logNorm_mem_Icc hτ hJPos hV
  have hDepthEstimate := approximate_rules_of_valuation_control L hH hDepthOne ξ Z w σ _ hFrobeniusAtOrigin (hR _ hScaledFrobeniusEq)
  obtain ⟨hLowerBound, hLabelEstimate⟩ := hs p W ζ ξ σ l Z w y' hSampleInput hU hFApplied hSampleBound hSigmaMem
  have hSampleWeightPos : 0 < scaledRelativeMass ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hLowerBound) (Nat.cast_nonneg _)
  have hatom : ∀ a : Constraint T.ι T.V, atomCount (LatticeExpression.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, hUpAtomCount, hGamma, hGammaBound, hlen, hLabelBound⟩ := isWindowWeight.rule_component_bounds_of_wellFormed T hScale k' (by omega) r hr
  have hRuleSizeOne : atomCount r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm2 (y r.z f.ϖ) / J * f.g ∧
      logNorm2 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨hDepthLower, hDepthUpper⟩ := hDepthOne r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hLabelBound f hf
    have hKLeThreeK : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg hDepthLower hg0,
      ((mul_le_mul hDepthUpper hgk hg0 zero_le_one).trans_eq (one_mul _)).trans hKLeThreeK⟩
  obtain ⟨hSumNonneg, hC⟩ := list_sum_bounds_of_length_le r.pl (fun f => logNorm2 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have hGammaEstimate := comparison_rule_error_le_inv_k T.k (D k') m _ r.γ _ hk rfl hLowerBound hSumNonneg hC hGamma hGammaBound
  have ht := isWindowWeight.weighted_ratio_error_bound r.pl (fun f => logNorm2 (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ f.P))
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S)
      (evalScaledStage ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => normalizedDimensionGain p T.dep (s.N * σ) y' r.S f.P)
    (fun f => normalizedDimensionGain p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ (r.K T.o)))
    (normalizedDimensionGain p T.dep (s.N * σ) y' r.S (r.K T.o)) (scaledRelativeMass ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) hSampleWeightPos (by positivity) (fun f hf => (hc f hf).1)
    (hLabelEstimate _ _ hS hK (by rw [hRuleSizeOne]; omega))
    (fun f hf => by
      obtain ⟨-, -, hLabelMem, hLabelCondition, hAtomBound3⟩ := hLabelBound f hf
      exact ⟨hLabelEstimate _ _ hS hLabelMem (by rw [hRuleSizeOne]; omega),
        hLabelEstimate _ _ hS hAtomBound3 (by rw [hRuleSizeOne, hatom]; omega)⟩)
    (hDepthEstimate r hr)
  exact ht.trans (add_le_add le_rfl hGammaEstimate)

end ArithmeticCore.NumberFields
