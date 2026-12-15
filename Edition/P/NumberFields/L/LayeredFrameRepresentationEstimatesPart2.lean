/- Reading edition
Combines layered chain laws, weight estimates, filtration bounds and representation
metrics to derive estimates for represented frame values.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem expansion_weighted_stage_reduction : weightedDegreeLowerBoundReduction := by
  intro hBaseTransfer initialInput hInitialConsequence hFiltrationLaws _ hStageReduction hSecondConseq A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have hAStep := a.auxiliary_structure_of_components N s t y hN hst hrp
  have hmid : K.TowerSandwichBounds y := (hFiltrationLaws K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hRep := (hBaseTransfer K.S a.F).rep _ _ y _ _ _ hrp.2
  have hScaledRep : K.S.HasModApproxInvariantApprox a.F y (N * K.invLogPow 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hRep
    exact hRep
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJPos := hK.j_pos
  have hKBase := hK.eventually_one_le_lam
  have hErr10Pos := hK.errorBound_pos 10
  have hErr40Pos := hK.errorBound_pos 40
  have hErr50Pos := hK.errorBound_pos 50
  have he0 : 0 ≤ (N : ℝ) * K.invLogPow 50 := mul_nonneg (Nat.cast_nonneg N) hErr50Pos.le
  have htop := a.top y (N * K.invLogPow 50) hmid he0 hScaledRep
  unfold LocalExpansionData.localFiltrationValue at htop
  have hStageBound := ((hStageReduction K hK).2 a.F a.finiteBlockFiltration a.hCoordFamily (initialInput K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.hundred_mul_pow_le_pow_nat (show 10 <        59 by norm_num)
  have hSecond := (hSecondConseq K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hStageBound hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : norm2 y.center2 ≤ N * (9 / 10 * K.Q * K.lam) + N * K.invLogPow 50 := by
    have hw := ((hInitialConsequence K dep τ hK hS).weighted_bound_le N s t hst).1
    have := (abs_le.1 hSecond).2
    linarith
  have hQe : (K.Q : ℝ) * K.invLogPow 10 = K.invLogPow 9 := hK.q_mul_invLogPow_succ 9
  have hPowMulEq : (K.Q : ℝ) ^ 11 * K.invLogPow 50 = K.invLogPow 39 := hK.Q_pow_mul_invLogPow (by norm_num)
  have hInvLogLeLam : K.invLogPow 50 ≤ K.lam := by
    have := hK.errorBound_antitone (show 0 ≤ 50 by norm_num)
    rwa [ValueContext.Admissible6.invLogPow_zero] at this
  have hHundred10 := hK.hundred_mul_invLogPow_le (show 9 < 10 by norm_num)
  have hHundred39 := hK.hundred_mul_invLogPow_le (show 9 < 39 by norm_num)
  have hHundred40 := hK.hundred_mul_invLogPow_le (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hJPos.le) (zero_le_one.trans hKBase)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 hKBase
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 hJPos.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.invLogPow 10 * K.J * norm2 y.center2 ≤
      K.invLogPow 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.invLogPow 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg hErr10Pos.le hJPos.le)
  have a2 : K.invLogPow 10 * K.J * (N * K.invLogPow 50) ≤ K.invLogPow 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.invLogPow 10 * K.J * (N * K.invLogPow 50) = (K.invLogPow 10 * K.J * N) * K.invLogPow 50 := by ring
      _ ≤ (K.invLogPow 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left hInvLogLeLam (mul_nonneg (mul_nonneg hErr10Pos.le hJPos.le) (Nat.cast_nonneg N))
      _ = K.invLogPow 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.invLogPow 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.invLogPow 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have hProdEq : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.invLogPow 50) =
      K.invLogPow 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hPowMulEq]; ring
  have hMulLe40 : K.invLogPow 40 * K.J ≤ K.invLogPow 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 hErr40Pos.le
  have hMul10Le := mul_le_mul_of_nonneg_right hHundred10 hP0
  have hMul39Le := mul_le_mul_of_nonneg_right hHundred39 hP0
  have hMul40Le := mul_le_mul_of_nonneg_right hHundred40 hP0
  have hMul9Nonneg := mul_nonneg (hK.errorBound_pos 9).le hP0
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
