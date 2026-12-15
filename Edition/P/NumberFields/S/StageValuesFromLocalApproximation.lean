/- Reading edition
Combines a distance bound for submodules sharing a local approximation with constrained
value estimates and inverse logarithmic error bounds to derive a stage value lower bound.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.E.InfiniteDepthScaling (hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem constrained_value_sub_dist_le {A : LocalExpansionData} {c : ℝ} (hL : BoxEstimates A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.bracket2 q).volume3 p = 0) {T T' : A.M.Sub Unit} (hIndexWeightEq : A.indexWeight T' = A.indexWeight T) :
    A.constrainedValue q p T - Real.log (q : ℕ) * (√(ValuedLattice.dist2 T T') * dist p ImportedChain.o) ≤ A.constrainedValue q p T' := by
  have h := (hL.twist.distBound2 q p p hp hp).2.2 T T'
  have hLogBound28 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 hLogBound28
  rw [mul_sub] at hb
  simp only [LocalExpansionData.constrainedValue, hIndexWeightEq]
  linarith

private theorem log_mul_sqrt_mul_le {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hN : K.Admissible6) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.invLogPow 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.prime_pow_real_pos 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have hLogBound28 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQPowSplit : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have hQPowEightNe := (hN.prime_pow_real_pos 8).ne'
  have hQPowSevenNe := (hN.prime_pow_real_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg hLogBound28 hr0) (by have := hN.prime_pow_real_pos 15; positivity)
    _ = K.invLogPow 7 * K.J := by
        rw [ValueContext.invLogPow, ValueContext.lam, hQPowSplit]
        field_simp

private theorem dist_le_of_common_local_approx (slotDegree : LocalApproximationLatticeLaws) {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ) (hN : K.Admissible6)
    (hS : RectangleRepresentation K dep τ) {T T' : A.M.Sub Unit} {U : LocalSubmoduleFamily K dep}
    (h : a.HasLocalSubmoduleApproximation T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.HasLocalSubmoduleApproximation T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    ValuedLattice.dist2 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_mul_pow_le_pow_nat (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (slotDegree a hN hS).2 T T' U _ _ 3 3 h h' hc
  have hPowLe : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_real_pos 32) (hN.pow_mono2 (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.hundred_mul_div_pow_le zero_le_one (by norm_num)
  have hRecipQPowLe : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_real_pos 30) (hN.pow_mono2 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.prime_pow_real_pos 32)).le
  linarith

private theorem sum_inv_log_errors_le {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hN : K.Admissible6) :
    K.invLogPow 4 * K.J + K.invLogPow 7 * K.J + K.invLogPow 10 * K.J ≤ K.invLogPow 2 * K.J := by
  have h1 := hN.errorBound_antitone (i := 4) (j := 7) (by norm_num)
  have h2 := hN.errorBound_antitone (i := 7) (j := 10) (by norm_num)
  have h3 := hN.hundred_mul_invLogPow_le (i := 2) (j := 4) (by norm_num)
  have h4 := hN.errorBound_pos 4
  have h := mul_le_mul_of_nonneg_right (show K.invLogPow 4 + K.invLogPow 7 + K.invLogPow 10 ≤ K.invLogPow 2 by linarith)
    hN.j_pos.le
  rw [add_mul, add_mul] at h
  exact h

theorem stage_value_lower_bound_reduction : StageValueLowerBoundReduction := by
  intro _ slotDegree auxParam A n ι _ _ K dep τ a hN hS V z x hz hx hExtra
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.additionLawsExistIff
  set l := V.level2 x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have hConstrLower : -(K.invLogPow 4 * K.J) ≤ A.constrainedValue a.q a.Λ T₀ := V.hFlat8 _ _ _ hb
  have hadm : ∀ w, a.IsAdmissibleExtension w → HasScaledCoefficientBound K a.q a.SubmodulesInCoordinateSpan 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have hZeroAdm : a.IsAdmissibleExtension 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := auxParam a hN hS V
  have hTransferZero : ∀ T, A.actOnSub (a.mv 0) T = T := fun T => by
    rw [a.actOn_zero]
    exact A.act2.one Unit T
  have hT0Prop : A.Generated T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.hAdapted9 0 (hadm 0 hZeroAdm))).1.1
    rwa [hTransferZero] at this
  have hinv : ∀ g : finiteRenamingGroup, A.constrainedValue a.q (g • a.Λ) (A.actOnSub g T₀) = A.constrainedValue a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ hT0Prop
  have hIndexWeightEq : ∀ g : finiteRenamingGroup, A.indexWeight (A.actOnSub g T₀) = A.indexWeight T₀ := fun g => A.deg_action_of_generated g hT0Prop
  have hvol : ∀ g : finiteRenamingGroup, (A.bracket2 a.q).volume3 (g • a.Λ) = 0 :=
    fun g => (A.height_smul_origin_fixed a.q g a.Λ).1.trans a.volume3
  have hsum := sum_inv_log_errors_le hN
  have hNProp := hN.j_pos
  have hErrorSevenPos := hN.errorBound_pos 7
  have hErrorTenPos := hN.errorBound_pos 10
  have hProdPos := mul_pos hErrorTenPos hNProp
  change -(K.invLogPow 2 * K.J) ≤ A.constrainedValue a.q (a.mv z • a.Λ) (A.actOnSub (a.mv x.y) T₀)
  rcases hExtra with hy | ⟨hy, hst⟩ | ⟨hZNonneg3, aeval_smul_of_isHomogeneous25⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, hTransferZero]
    have hStepZ := (hv1 (a.mv z) z x.s x.t l hW (a.hAdapted9 z (hadm z hz))).2 hst
    have hStepZero := (hv1 (a.mv 0) 0 x.s x.t l hW (a.hAdapted9 0 (hadm 0 hZeroAdm))).2 hst
    rw [hTransferZero] at hStepZero
    have hd : ValuedLattice.dist2 (A.actOnSub (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      dist_le_of_common_local_approx slotDegree a hN hS hStepZ hStepZero
    have hc := constrained_value_sub_dist_le hL (hvol (a.mv z)) (T := A.actOnSub (a.mv z) T₀) (T' := T₀)
      (hIndexWeightEq (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) ImportedChain.o = dist a.Λ ImportedChain.o := by
      calc dist (a.mv z • a.Λ) ImportedChain.o = dist (a.mv z • a.Λ) (a.mv z • (ImportedChain.o : A.X a.q)) := by
            rw [(A.height_smul_origin_fixed a.q (a.mv z) ImportedChain.o).2]
        _ = dist a.Λ ImportedChain.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) ImportedChain.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.distBound2
    have hm : Real.log (a.q : ℕ) * (√(ValuedLattice.dist2 (A.actOnSub (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) ImportedChain.o) ≤ K.invLogPow 7 * K.J := log_mul_sqrt_mul_le hN hd dist_nonneg hlip
    clear hv1 hStepZ hStepZero hlip hdist hinv hIndexWeightEq hvol hTransferZero hT0Prop
    linarith
  · rw [hZNonneg3, a.actOn_zero, one_smul]
    obtain ⟨h, hSmallMove, hoff⟩ := a.small x.y aeval_smul_of_isHomogeneous25
    have hOffFst := (hv1 h x.y x.s x.t l hW hoff).1
    have hAdmFst := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.hAdapted9 x.y (hadm _ hxa))).1
    have hd : ValuedLattice.dist2 (A.actOnSub h T₀) (A.actOnSub (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      dist_le_of_common_local_approx slotDegree a hN hS hOffFst hAdmFst
    have hc := constrained_value_sub_dist_le hL a.volume3 (T := A.actOnSub h T₀) (T' := A.actOnSub (a.mv x.y) T₀)
      ((hIndexWeightEq (a.mv x.y)).trans (hIndexWeightEq h).symm)
    have hm := log_mul_sqrt_mul_le hN hd dist_nonneg a.distBound2
    have hTwistFst := (hL.twist.distBound2 a.q a.Λ (h • a.Λ) a.volume3 (hvol h)).1 (A.actOnSub h T₀)
    rw [hinv, dist_comm] at hTwistFst
    have hTransferLower := (abs_le.1 hTwistFst).1
    clear hv1 hOffFst hAdmFst hoff hinv hIndexWeightEq hvol hTransferZero hT0Prop hTwistFst
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
