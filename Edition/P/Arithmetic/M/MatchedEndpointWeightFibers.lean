/- Reading edition
Shows that separated terminal and true coordinates have identical combined weight fibers
whenever the corresponding slot weights agree with the prescribed parameters.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem ChainLayout.separatedByPoints_base (hR : ChainLayout K dep τ) :
    SeparatedByPoints (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) fun β => (Sum.inr (β, true) : LayeredIndex K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.injective8 h), fun β β' => ?_⟩
  show chainIndex K dep β (slotExponent K τ (G.SignedDigitExpansion.slot β)) ≠ _
  exact hR.hChainNeInr β β' _

theorem ChainLayout.weight_base_eq_true_of_eq (hR : ChainLayout K dep τ) (ω : ι → ℝ≥0) (β : SignedDigitExpansion dep)
    (h : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)) :
    (fun j => (prodA K dep τ + rightLayerWeights K dep τ ω) (base_proof K dep τ (β, false), j)) =
      fun j => (prodA K dep τ + rightLayerWeights K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : rightLayerWeights K dep τ ω (base_proof K dep τ (β, false), j) = 0 := (hR.hRestrict17 ω).1 (β, false) j
  show prodA K dep τ (base_proof K dep τ (β, false), j) + rightLayerWeights K dep τ ω (base_proof K dep τ (β, false), j) =
    0 + exceptionRateNNReal K dep τ ω ((β, true), j)
  rw [h₁, hR.hTauSlot β j]
  simp [exceptionRateNNReal, h]

theorem primeException_holds : PrimeExceptionReduction := by
  intro _ initialInput firstConsequence auxiliaryInput secondConsequence stepInput
  intro A d n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := initialInput K dep τ hK hS
  have L := firstConsequence K hK (LayeredIndex K dep)
  have h2 : 1 + 1 ≤ K.Q ^ 60 := le_trans (by norm_num) (le_trans hK.Q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have hSixLeQPow : 3 + 3 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.Q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have hFirstEst : K.WittRepresentable R.Z (prodA K dep τ + rightLayerWeights K dep τ ω) (R.y₀ ⊞₂ R.Θ ω) (K.invLogPow 60 + K.invLogPow 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ _ R.extension9 (R.consistency ω) h2
  have hMv := L.mv _ _ _ _ _ _ g R.hCoordFamily.1 hFirstEst
  have hOff := L.off _ (map_mem2 (embeddedDigitShear K dep τ z) R.Z) _ _ _ 99 _ hoff hMv
  have hSmulEst : K.WittRepresentable R.Z (prodA K dep τ + rightLayerWeights K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω)) (K.invLogPow 60 + K.invLogPow 60 + 1) 99 (1 + 1 + 1) := by
    refine (stepInput K (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) (fun β => (Sum.inr (β, true) : LayeredIndex K dep))
      (fun β => z (G.SignedDigitExpansion.slot β)) R.Z _ _ _ 99 _ hR.separatedByPoints_base fun β => ?_).1 hOff
    by_cases h : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => level2 f l) (hR.weight_base_eq_true_of_eq ω β h)
    · exact Or.inl (hz _ h)
  have hAuxCard := (auxiliaryInput K hK R.Z R.Z (budget K dep) g R.hCoordFamily (fun α => (hR.size α).2) hR.card.1).2.1
  have hd := (secondConsequence K hK R.Z _ _ _ _ _ _ 99 100 _ _ hAuxCard hSmulEst hFirstEst (by norm_num) (by norm_num) hSixLeQPow)
  have one_le := hK.one_le_inv_log_pow_of_le_sixty (i := 60) (by norm_num)
  have hActionDistLe : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.invLogPow 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.towerSpan q m ω) (R.towerSpan q m ω) ≤ m * (7 * K.invLogPow 60) := by
    unfold boundedProductExpansion.towerSpan
    rw [← (A.placeData_actOn q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 ImportedChain.o).1]
    refine ((A.pl q).center_dist_le _ _).trans ?_
    rw [EquivariantModel.actOn_smul, ← EquivariantModel.smul_eq_actOn, MetricCone.dist_smul_smul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hActionDistLe (Nat.cast_nonneg m)
  have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hMLogLe : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ hK.xs2.1)
  have hfin : K.L * (7 * K.invLogPow 60) ≤ K.invLogPow 10 * K.J := by
    have e₁ := hK.hundred_mul_inv_log_pow_le_of_lt (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.errorBound_pos 73
    have e₃ := ValueContext.Admissible6.l_mul_inv_log_pow (K := K) 60
    have hScaleBound := hK.j_pos
    calc K.L * (7 * K.invLogPow 60) = 7 * (K.invLogPow 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.invLogPow 73 * K.J := by nlinarith
      _ ≤ K.invLogPow 10 * K.J := mul_le_mul_of_nonneg_right e₁ hScaleBound.le
  calc Real.log (q : ℕ) * dist (g • R.towerSpan q m ω) (R.towerSpan q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.invLogPow 60)) := mul_le_mul_of_nonneg_left hν hLogQNonneg
    _ = (m * Real.log (q : ℕ)) * (7 * K.invLogPow 60) := by ring
    _ ≤ K.L * (7 * K.invLogPow 60) := mul_le_mul_of_nonneg_right hMLogLe (by linarith)
    _ ≤ K.invLogPow 10 * K.J := hfin

end ArithmeticCore.E.InfiniteDepthScaling
