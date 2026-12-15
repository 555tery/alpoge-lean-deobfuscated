/- Reading edition
Bounds changes in constrained values for equal degree elements using lattice distance and
combines prime frame approximation estimates with inverse logarithmic error bounds.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem constrainedValue_sub_le_of_same_degree (t2 : hMulLe17) {A : ArithmeticModel} (d : DegreeTheory A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).volume3 p = 0) {T T' : A.M.Sub Unit} (hIndexWeightEq : d.deg T' = d.deg T) :
    constrainedValue d q p T - Real.log (q : ℕ) * (√(ValuedLattice.dist2 T T') * dist p ImportedChain.o) ≤ constrainedValue d q p T' := by
  have h := (t2 A d q p p hp hp).2.2.1 T T'
  have hLogBound28 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 hLogBound28
  rw [mul_sub] at hb
  simp only [constrainedValue, hIndexWeightEq]
  linarith

theorem log_mul_sqrt_le_invLogPow_seven {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ValueContext d n} (hN : K.Admissible6) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.invLogPow 7 * K.J := by
  have hQ := hN.prime_pow_real_pos 15
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have hLogBound28 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hIndexJ := hN.j_pos
  have hl := hN.eventually_lam_pos
  have hQPowSplit : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have hQPowEightNe := (hN.prime_pow_real_pos 8).ne'
  have hQPowSevenNe := (hN.prime_pow_real_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg hLogBound28 hr0) (by positivity)
    _ = K.invLogPow 7 * K.J := by
        rw [ValueContext.invLogPow, ValueContext.lam, hQPowSplit]
        field_simp

theorem dist_le_of_two_witnesses (slotDegree : LocalApproximationLatticeLaws) {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ) (hN : K.Admissible6)
    (hS : RectangleRepresentation K dep τ) {T T' : A.M.Sub Unit} {U : LocalSubmoduleFamily A n (IsPlaneNorm dep)}
    (h : a.HasLocalSubmoduleApproximation T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.HasLocalSubmoduleApproximation T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    ValuedLattice.dist2 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_mul_q_pow_le_of_lt (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (slotDegree a hN hS).2 T T' U _ _ 3 3 h h' hc
  have hPowLe : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_real_pos 32) (hN.pow_mono2 (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 := hN.hundred_mul_div_pow_le_of_lt zero_le_one (by norm_num)
  have hRecipQPowLe : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_real_pos 30) (hN.pow_mono2 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.prime_pow_real_pos 32)).le
  linarith

theorem invLogPow_four_seven_ten_le_two {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ValueContext d n} (hN : K.Admissible6) :
    K.invLogPow 4 * K.J + K.invLogPow 7 * K.J + K.invLogPow 10 * K.J ≤ K.invLogPow 2 * K.J := by
  have h1 := hN.errorBound_antitone (i := 4) (j := 7) (by norm_num)
  have h2 := hN.errorBound_antitone (i := 7) (j := 10) (by norm_num)
  have h3 := hN.hundred_mul_inv_log_pow_le_of_lt (i := 2) (j := 4) (by norm_num)
  have h4 := hN.errorBound_pos 4
  have h := mul_le_mul_of_nonneg_right (show K.invLogPow 4 + K.invLogPow 7 + K.invLogPow 10 ≤ K.invLogPow 2 by linarith) hN.j_pos.le
  rw [add_mul, add_mul] at h
  exact h

theorem witnessCase_holds : WitnessCaseReduction := by
  intro scalingLaws slotDegree transferInput A d n ι _ _ K dep τ a hN hS V z x hz hx hZXCond
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  set l := V.level2 x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have hBaseValueLower : -(K.invLogPow 4 * K.J) ≤ constrainedValue d a.q a.Λ T₀ := V.hFlat8 _ _ _ hb
  have hZeroAdmissible : a.IsAdmissibleExtension 0 := fun i => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := transferInput a hN hS V
  have hZeroMoveIdentity : ∀ T, actOnSub A (a.mv 0) T = T := fun T => by
    rw [a.actOn_zero]
    exact A.act.one Unit T
  have hBaseAdmissible : A.Generated T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.hAdapted9 0 hZeroAdmissible)).1.1
    rwa [hZeroMoveIdentity] at this
  have hinv : ∀ g : finiteRenamingGroup, constrainedValue d a.q (g • a.Λ) (actOnSub A g T₀) = constrainedValue d a.q a.Λ T₀ :=
    fun g => (scalingLaws.exact.t1 A d a.q g a.Λ).2.1 T₀ hBaseAdmissible
  have hIndexWeightEq : ∀ g : finiteRenamingGroup, d.deg (actOnSub A g T₀) = d.deg T₀ := fun g => d.act g T₀ hBaseAdmissible
  have hvol : ∀ g : finiteRenamingGroup, (A.pl a.q).volume3 (g • a.Λ) = 0 := fun g => (A.height_smul_origin_fixed a.q g a.Λ).1.trans a.volume3
  have hsum := invLogPow_four_seven_ten_le_two hN
  have hIndexJ := hN.j_pos
  have hErrorSevenPos := hN.errorBound_pos 7
  have hErrorTenPos := hN.errorBound_pos 10
  have hErrorProductPos := mul_pos hErrorTenPos hIndexJ
  show -(K.invLogPow 2 * K.J) ≤ constrainedValue d a.q (a.mv z • a.Λ) (actOnSub A (a.mv x.y) T₀)
  rcases hZXCond with hy | ⟨hy, hst⟩ | ⟨hZNonneg3, aeval_smul_of_isHomogeneous25⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, hZeroMoveIdentity]
    have hMoveZRelation := (hv1 (a.mv z) z x.s x.t l hW (a.hAdapted9 z hz)).2 hst
    have hMoveZeroRelation := (hv1 (a.mv 0) 0 x.s x.t l hW (a.hAdapted9 0 hZeroAdmissible)).2 hst
    rw [hZeroMoveIdentity] at hMoveZeroRelation
    have hd : ValuedLattice.dist2 (actOnSub A (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 := dist_le_of_two_witnesses slotDegree a hN hS hMoveZRelation hMoveZeroRelation
    have hc := constrainedValue_sub_le_of_same_degree scalingLaws.exact.t2 d (hvol (a.mv z)) (T := actOnSub A (a.mv z) T₀) (T' := T₀)
      (hIndexWeightEq (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) ImportedChain.o = dist a.Λ ImportedChain.o := by
      calc dist (a.mv z • a.Λ) ImportedChain.o = dist (a.mv z • a.Λ) (a.mv z • (ImportedChain.o : A.X a.q)) := by
            rw [(A.height_smul_origin_fixed a.q (a.mv z) ImportedChain.o).2]
        _ = dist a.Λ ImportedChain.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) ImportedChain.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.distBound2
    have hm : Real.log (a.q : ℕ) * (√(ValuedLattice.dist2 (actOnSub A (a.mv z) T₀) T₀) * dist (a.mv z • a.Λ) ImportedChain.o) ≤
        K.invLogPow 7 * K.J := log_mul_sqrt_le_invLogPow_seven hN hd dist_nonneg hlip
    have hc' : constrainedValue d a.q a.Λ T₀ - Real.log (a.q : ℕ) * (√(ValuedLattice.dist2 (actOnSub A (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) ImportedChain.o) ≤ constrainedValue d a.q (a.mv z • a.Λ) T₀ := hc
    clear hv1 hMoveZRelation hMoveZeroRelation hc hlip hdist hinv hIndexWeightEq hvol hZeroMoveIdentity hBaseAdmissible
    linarith
  · rw [hZNonneg3, a.actOn_zero, one_smul]
    obtain ⟨h, hSmallMove, hoff⟩ := a.small x.y aeval_smul_of_isHomogeneous25
    have hSmallMoveResult := (hv1 h x.y x.s x.t l hW hoff).1
    have hMoveYResult := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.hAdapted9 x.y hxa)).1
    have hd : ValuedLattice.dist2 (actOnSub A h T₀) (actOnSub A (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      dist_le_of_two_witnesses slotDegree a hN hS hSmallMoveResult hMoveYResult
    have hc := constrainedValue_sub_le_of_same_degree scalingLaws.exact.t2 d a.volume3 (T := actOnSub A h T₀) (T' := actOnSub A (a.mv x.y) T₀)
      ((hIndexWeightEq (a.mv x.y)).trans (hIndexWeightEq h).symm)
    have hm := log_mul_sqrt_le_invLogPow_seven hN hd dist_nonneg a.distBound2
    have hTransferAbsBound := (scalingLaws.exact.t2 A d a.q a.Λ (h • a.Λ) a.volume3 (hvol h)).1 (actOnSub A h T₀)
    rw [hinv, dist_comm] at hTransferAbsBound
    have hTransferLower := (abs_le.1 hTransferAbsBound).1
    clear hv1 hSmallMoveResult hMoveYResult hoff hinv hIndexWeightEq hvol hZeroMoveIdentity hBaseAdmissible hTransferAbsBound
    linarith

end ArithmeticCore.E.InfiniteDepthScaling
