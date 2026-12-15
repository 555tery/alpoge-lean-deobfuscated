/- Reading edition
Combines step estimates and a local factor network hypothesis to derive a transfer
statement for weighted prime frame data.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem normBound_holds : NormBoundReduction := by
  intro hScalingLaws hCoordBounds hRootBound A d n ι _ _ K dep τ a hK _ w x b hx hNormBound hD
  have hKCoordBounds := hCoordBounds K hK
  have hKRootBound := hRootBound K hK (IsPlaneNorm dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hScalingAux, hComp⟩ := hScalingLaws.patchState
  obtain ⟨hLCondition, hL2, hLPos2, hLBound⟩ := hK.ceil_inv_log_pow_four_bounds
  set L : ℕ := ⌈K.invLogPow 4⌉₊
  have hx1 : K.HasScaledBounds 1 x := hx.1
  obtain ⟨hfin, hXCondition, hXBound⟩ := hx1
  obtain ⟨hrf, hrAux, hrSpec, hrn, -, c, hc1, hcBound, hEstimate⟩ :=
    hScalingLaws.exact.all_statements_of_orthogonal_to_both A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.volume3 hfin hXCondition hLPos2
  set r := EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hRAtTwo : K.HasScaledBounds 2 r := by
    unfold ValueContext.HasScaledBounds
    refine ⟨hrf, hrAux.mono (by omega), ?_⟩
    have h0 := hK.d_zero_pos
    push_cast at hXBound ⊢
    linarith
  have hTwoLeQPowTen : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.Q_lower_bound.trans (Nat.le_self_pow (by norm_num) _))
  have hRMid : K.TowerSandwichBounds r := hKCoordBounds.mid 2 r hRAtTwo hTwoLeQPowTen
  have hXEstimate := hKRootBound.shift16 a.F w x (K.invLogPow 60) 100 1 hx
  have hCompEstimate := hComp K.S a.F x (K.invLogPow 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (UnitIntervalModel.foldBelow ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (UnitIntervalModel.admissible_fold _ _) (UnitIntervalModel.lipschitz_fold _ _) hXEstimate
  have hπ := hK.piBound2.1
  have hμ := hK.mu_nonneg
  have hQPowTenBound := hK.one_le_lam_pow 10
  have hREstimate : HasBoundedFibers.HasModApproxInvariantApprox K.S a.F r (K.invLogPow 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    hScalingAux K.S a.F r _ _ _ _ _ _ hCompEstimate le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.invLogPow 60) hRMid (hK.errorBound_pos 60).le hREstimate
  have hJPos := hK.j_pos
  have hLamBound := hK.eventually_one_le_lam
  have hLamJNonneg : 0 ≤ K.lam * K.J := by positivity
  have hQMulInvLogTen : (K.Q : ℝ) * K.invLogPow 10 = K.invLogPow 9 := hK.q_mul_inv_log_pow_succ 9
  have hQPowMulInvLog : (K.Q : ℝ) ^ 11 * K.invLogPow 60 = K.invLogPow 49 := hK.q_pow_mul_inv_log_pow_of_eq_add (a := 11) (i := 49) (j := 60) rfl
  have hInvLogFourSq : K.invLogPow 4 * K.invLogPow 4 = K.invLogPow 8 * K.lam := ValueContext.Admissible6.inv_log_pow_mul_inv_log_pow (K := K) 4 4
  have hInvLogFortyLeNine := hK.hundred_mul_inv_log_pow_le_of_lt (i := 9) (j := 40) (by norm_num)
  have hInvLogFortyNineLeNine := hK.hundred_mul_inv_log_pow_le_of_lt (i := 9) (j := 49) (by norm_num)
  have hInvLogNineLeEight := hK.hundred_mul_inv_log_pow_le_of_lt (i := 8) (j := 9) (by norm_num)
  have hInvLogFourPos := hK.errorBound_pos 4
  have hInvLogTenPos := hK.errorBound_pos 10
  have hInvLogFortyPos := hK.errorBound_pos 40
  have t1 : K.invLogPow 10 * K.J * norm2 r.center2 ≤ K.invLogPow 9 * (K.lam * K.J) := by
    calc K.invLogPow 10 * K.J * norm2 r.center2 ≤ K.invLogPow 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans hNormBound) (by positivity)
      _ = (K.Q * K.invLogPow 10) * (K.lam * K.J) := by ring
      _ = K.invLogPow 9 * (K.lam * K.J) := by rw [hQMulInvLogTen]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.invLogPow 60 = K.invLogPow 49 * (K.lam * K.J) := by
    rw [← hQPowMulInvLog]; ring
  have hInvLogFortyJLe : K.invLogPow 40 * K.J ≤ K.invLogPow 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hLamBound (mul_nonneg hInvLogFortyPos.le hJPos.le)
    nlinarith
  have hInvLogSumLe : K.invLogPow 49 * (K.lam * K.J) + K.invLogPow 40 * (K.lam * K.J) ≤ K.invLogPow 9 * (K.lam * K.J) :=
    by nlinarith
  have all_statements_of_orthogonal_to_both : 4 * (K.invLogPow 9 * (K.lam * K.J)) ≤ K.invLogPow 8 * (K.lam * K.J) := by nlinarith
  have hDiffLeInvLogEight : -localFiltrationValue d a.q a.Λ r + localFiltrationValue d a.q a.Λ x ≤ K.invLogPow 8 * (K.lam * K.J) := by
    have hD' : localFiltrationValue d a.q a.Λ x ≤ 2 * (K.invLogPow 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hcBound
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have hLCastPos : (0 : ℝ) < L := by exact_mod_cast hLPos2
    have h1 : (L : ℝ) * constrainedValue d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.invLogPow 4 * K.J)) := mul_lt_mul_of_pos_left hlt hLCastPos
    have h2 : (L : ℝ) * (-(K.invLogPow 4 * K.J)) ≤ K.invLogPow 4 * (-(K.invLogPow 4 * K.J)) :=
      mul_le_mul_of_nonpos_right hLCondition (by nlinarith)
    have h3 : K.invLogPow 4 * (-(K.invLogPow 4 * K.J)) = -(K.invLogPow 8 * (K.lam * K.J)) := by
      rw [show K.invLogPow 4 * (-(K.invLogPow 4 * K.J)) = -((K.invLogPow 4 * K.invLogPow 4) * K.J) by ring, hInvLogFourSq]; ring
    linarith

end ArithmeticCore.E.InfiniteDepthScaling
