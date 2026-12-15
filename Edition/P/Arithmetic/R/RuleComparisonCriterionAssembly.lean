/- Reading edition
Combines rule and height bounds with rescaling, error, and prime scale estimates to
establish the implication from comparison to the rule criterion.
-/

import P.Arithmetic.R.RuleHeightAndComputabilityConditions

namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem comparison_to_rule_criterion2 (h1 : wellFormedRuleBounds) (h2 : rulePieceHeightRatioBounds) (h3 : scalePosOfPrimeUpperBound) (h4 : rescaledWeightedRuleInequality) (h5 : listSumBoundsOfLengthLe)
    (h6 : rescaledRuleErrorBound) (h7 : comparisonStageParameterBounds) (hMulLe33 : comparisonPrimeScaleBounds) : ArithmeticCore.E.comparisonToRuleCriterion := by
  intro degreeParam FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have hKSuccLe : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hEpsProductBound, hsN, hOneLeRoot, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, hKm, hBetaPos, hmN⟩ := h7 T.k (degreeParam (20 * T.k ^ 4)) (2 * T.k * degreeParam (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hOneLeRoot
  intro J hFPLeJ M hM hHeightCond
  have hJ1 : ((FP (2 * T.k * degreeParam (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hFPLeJ
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have hMHeightLe : ArithmeticCore.integerLogHeight M ≤ ((2 * T.k * degreeParam (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hHeightCond.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKm) hJNonneg)
  obtain ⟨q, hq, hQSpec, hTwoLe, hy⟩ := hP T s (2 * T.k * degreeParam (20 * T.k ^ 4)) hT hτ hKm hBetaPos hEpsProductBound hsN hmN J hJ1 M hM hMHeightLe
  have hJPos : 0 < J := h3 q J hq hJNonneg hTwoLe
  refine ⟨q, hq, hQSpec, hTwoLe, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hExistsE, hU, hProdNonneg, hSigmaMem, hR⟩ := hy y e hV
  obtain ⟨hAuxLower, hAuxUpper, hkp, hSigmaBound⟩ :=
    hMulLe33 T.k (degreeParam (20 * T.k ^ 4)) (2 * T.k * degreeParam (20 * T.k ^ 4)) p s.N σ hk rfl hOneLeRoot hsN hProdNonneg hSigmaMem
  refine ⟨p, hp, s.N * σ, hNotDvdProduct, hkp, hAuxLower, hAuxUpper, fun y' hy' => ?_⟩
  obtain ⟨hLocalBound, hLocalSpec⟩ := hs p W ζ σ E y' hExistsE hU hSigmaBound hSigmaMem
  have hRAtY := hR y' hy'
  have hYBound := h2 T _ J q y e hT hJPos hV
  intro r hr
  obtain ⟨hS, hK, hUpAtomCount, hGamma, hGammaBound, hlen, hLabelBound⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ∧ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have hFactorEstimate := hYBound r hr f hf
    have h2' := hLabelBound f hf
    refine ⟨mul_nonneg hFactorEstimate.1 h2'.1, ?_⟩
    have := mul_le_mul hFactorEstimate.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hSumBound, hC⟩ := h5 r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hGammaEstimate := h6 T.k (degreeParam (20 * T.k ^ 4)) (2 * T.k * degreeParam (20 * T.k ^ 4)) _ r.γ _ hk rfl hLocalBound hSumBound hC hGamma hGammaBound
  have hWeightPos : 0 < G.stageRelativeDimension s ζ E σ := by
    by_contra h
    push_neg at h
    have : (degreeParam (20 * T.k ^ 4) : ℝ) * G.stageRelativeDimension s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hSEqOne : atomCount r.S = 1 := rfl
  have ht := h4 r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' f.P))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S f.P)
    (fun f => ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (r.K T.o)))
    (ArithmeticCore.relativeDimensionGain p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.stageRelativeDimension s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * degreeParam (20 * T.k ^ 4) : ℕ) : ℝ)) hWeightPos (by positivity) (fun f hf => (hc f hf).1)
    (hLocalSpec _ _ hS hK (by rw [hSEqOne]; omega))
    (fun f hf => ⟨hLocalSpec _ _ hS (hLabelBound f hf).2.2.1 (by have := (hLabelBound f hf).2.2.2.1; rw [hSEqOne]; omega),
      hLocalSpec _ _ hS (hLabelBound f hf).2.2.2.2 (by rw [hSEqOne]; show 1 + 1 ≤ _; omega)⟩)
    (hRAtY r hr)
  exact ht.trans (add_le_add le_rfl hGammaEstimate)

end ArithmeticCore.E.LiftedConstraints
