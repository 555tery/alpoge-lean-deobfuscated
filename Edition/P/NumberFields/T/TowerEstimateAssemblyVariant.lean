/- Reading edition
Shows Q⁴² ≤ 2ʲ gives Q²¹ ≤ √2ʲ and combines transfer, filtration law and stage reductions
into the tower estimate assembly via a local filtration lower bound.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

namespace LocalValueUpperBoundOfGrowth

theorem pow_twenty_one_le_sqrt_two_pow {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end LocalValueUpperBoundOfGrowth

open LocalValueUpperBoundOfGrowth in
theorem tower_estimate_assembly_reduction : frobeniusStageReduction2 := by
  intro hBaseTransfer hTransfer hFiltration hFourthInput hStageReduce hSecondary A n ι _ _ K dep τ
    hN hS R q m hG
  unfold NegLocalFiltrationValueUpperBound
  intro y e hyMem he hNorm
  have hML : FiltrationBoundLaws K := hFiltration K hN
  obtain ⟨hOffSpec, -, -⟩ := hFourthInput K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := hOffSpec
  have hTranslate2 : K.S.relativeNearInvariant R.I₀ R.I (g • y) (2 * (norm2 y.center2 + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    hBaseTransfer K.S R.F R.I₀ R.I g y e (10 * K.π) _ 1 hNorm
      (hStageReduce K dep τ hN hS R q m g hoff)
  obtain ⟨hDepthPow, hDepthSecond, hDepthThird⟩ := hN.depth
  have hTransDist : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast hDepthPow
  have hTwoPowJZeroLe : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast hDepthSecond
  have hJZeroLeQSq : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hDepthThird
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := pow_twenty_one_le_sqrt_two_pow hN.qpow_pos.le hTransDist
  have hs0 : 0 < √2 ^ K.j₀ := (hN.prime_pow_real_pos 21).trans_le hs
  have hMove := hML.mv g y hyMem.1
  have hMovedSandwich : K.TowerSandwichBounds (g • y) := hMove.2.2.2.2 hyMem
  have hY : 0 ≤ norm2 y.center2 := normOf_nonneg _
  have hδ : 0 ≤ 2 * (norm2 y.center2 + e) := by positivity
  have hScaledRhoLe : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.depth5 := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.Q_lower_bound; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (hDepthSecond.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.Q_lower_bound; omega) (by norm_num))
      _ ≤ K.S.depth5 := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.rho_one_le_and_coe
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.D_pos2.le (one_le_mul_of_one_le_of_one_le (hN.one_le_lam_pow 10) hρ)
  have hSizeLogCostLe : K.S.sizeLogCost ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.sizeLogCost.trans (div_le_self hN.j_pos.le (hN.one_le_lam_pow 60))).trans hN.low.2.2.1).trans hX
  have hSizeLogCostNonneg : 0 ≤ K.S.sizeLogCost := by
    have := K.S.additionLawsExistIff.nonneg
    unfold IntervalDimensionModel.sizeLogCost
    positivity
  have hScaledCostLe : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.sizeLogCost) ≤ K.S.Db := by
    have hRhoTermNonneg : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.D_pos2.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.prime_pow_real_pos 42]) (hN.hundred_mul_pow_le_pow (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.sizeLogCost)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul hTwoPowJZeroLe (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 hRhoTermNonneg
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.Db := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.levelBounds3 < K.S.card := by
    apply hN.lt_card_of_le
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.hundred_mul_pow_le_pow (i := 2) (j := 10) (by norm_num)
      have a2 := hN.hundred_mul_pow_le_pow (i := 10) (j := 60) (by norm_num)
      have a3 := hN.one_le_lam_pow 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.levelBounds3 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.exceptionalPrimeBound_le_mu hN.levelBounds3.1 (by positivity)
    have hScaledLower := mul_le_mul_of_nonneg_right e1 hN.mu_nonneg
    linarith [hN.one_le_mu]
  have ha0 : 0 ≤ K.invLogPow 11 * K.J := mul_nonneg (hN.errorBound_pos 11).le hN.j_pos.le
  have hLamTermNonneg : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.prime_pow_real_pos 10).le hN.eventually_lam_pos.le) hN.j_pos.le
  have ha' : 0 ≤ K.invLogPow 60 * K.J := mul_nonneg (hN.errorBound_pos 60).le hN.j_pos.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_pos.le (hN.prime_pow_real_pos 60).le
  have main := hTransfer K.S R.I₀ R.I _ _ _ _ _ _ R.side.1 (fun l => R.side.2.2 l)
    (hSecondary K dep τ hN hS R q m hG) ha0 hLamTermNonneg ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (norm2 y.center2 + e)) e _
    hMovedSandwich hScaledRhoLe hScaledCostLe hTranslate2 hδ he hcard
  simp only [hMove.2.1] at main
  have hvol : (A.bracket2 q).volume3 (R.point2 q m) = 0 :=
    ((A.bracket2 q).center_properties ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hMovedVolZero : (A.bracket2 q).volume3 (g • R.point2 q m) = 0 := (A.height_smul_origin_fixed q g _).1.trans hvol
  have hFiltrationInvariant : A.localFiltrationValue q (g • R.point2 q m) (g • y) = A.localFiltrationValue q (R.point2 q m) y :=
    (K.S.additionLawsExistIff.twist.inv q g (R.point2 q m)).2 y hyMem.1
  have hTwistAtMovedY := (K.S.additionLawsExistIff.twist.distBound2 q (g • R.point2 q m) (R.point2 q m) hMovedVolZero hvol).2.1 (g • y)
  rw [hMove.2.1, hFiltrationInvariant] at hTwistAtMovedY
  have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hMLogQLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.xs2.1])
  have hScaledLEq : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.invLogPow 11 * K.J := by
    have h1 := ValueContext.Admissible6.L_mul_invLogPow (K := K) 0
    have h2 := hN.Q_pow_mul_invLogPow (a := 2) (i := 11) (j := 13) rfl
    rw [ValueContext.Admissible6.invLogPow_zero] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.invLogPow 13) * K.J := by rw [h1]; ring
      _ = 2 * K.invLogPow 11 * K.J := by rw [h2]
  have hLogDistLe : Real.log (q : ℕ) * (norm2 y.center2 * dist (g • R.point2 q m) (R.point2 q m)) ≤
      2 * K.invLogPow 11 * K.J * norm2 y.center2 :=
    calc Real.log (q : ℕ) * (norm2 y.center2 * dist (g • R.point2 q m) (R.point2 q m))
        ≤ Real.log (q : ℕ) * (norm2 y.center2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) hLogQNonneg
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm2 y.center2 := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm2 y.center2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMLogQLeL
            (mul_nonneg (by positivity) hN.eventually_lam_pos.le)) hY
      _ = 2 * K.invLogPow 11 * K.J * norm2 y.center2 := by rw [hScaledLEq]
  have s1 : -A.localFiltrationValue q (R.point2 q m) y ≤
      -A.localFiltrationValue q (R.point2 q m) (g • y) + 2 * K.invLogPow 11 * K.J * norm2 y.center2 := by
    have := (abs_le.1 hTwistAtMovedY).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with hsDef2
  have hJY : 0 ≤ K.J * norm2 y.center2 := mul_nonneg hN.j_pos.le hY
  have c0 : P / s ≤ K.invLogPow 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left hLamTermNonneg (hN.prime_pow_real_pos 21) hs
      _ = K.invLogPow 11 * K.J := by
          rw [hP, ValueContext.Admissible6.invLogPow_eq]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.invLogPow 60 * K.J) * norm2 y.center2 ≤ K.invLogPow 11 * K.J * norm2 y.center2 := by
    have g1 : (K.j₀ : ℝ) * K.invLogPow 60 ≤ K.invLogPow 11 :=
      calc (K.j₀ : ℝ) * K.invLogPow 60 ≤ (K.Q : ℝ) ^ 2 * K.invLogPow 60 :=
            mul_le_mul_of_nonneg_right hJZeroLeQSq (hN.errorBound_pos 60).le
        _ = K.invLogPow 58 := hN.Q_pow_mul_invLogPow rfl
        _ ≤ K.invLogPow 11 := hN.errorBound_antitone (by norm_num)
    calc (K.j₀ : ℝ) * (K.invLogPow 60 * K.J) * norm2 y.center2 = ((K.j₀ : ℝ) * K.invLogPow 60) * (K.J * norm2 y.center2) := by
          ring
      _ ≤ K.invLogPow 11 * (K.J * norm2 y.center2) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.invLogPow 11 * K.J * norm2 y.center2 := by ring
  have c2 : P * (2 * (2 * (norm2 y.center2 + e)) / s + 2 * (e + K.S.translateWitt)) =
      4 * (P / s) * norm2 y.center2 + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.translateWitt) := by ring
  have hScaledNormLe : 4 * (P / s) * norm2 y.center2 ≤ 4 * (K.invLogPow 11 * K.J) * norm2 y.center2 :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have hInvLogPowMulJLeP : K.invLogPow 11 * K.J ≤ P := by
    rw [hP, ValueContext.Admissible6.invLogPow_eq, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.eventually_lam_pos.le hN.j_pos.le) (hN.one_le_lam_pow 11)).trans
      (by nlinarith [hN.one_le_lam_pow 10, mul_pos hN.eventually_lam_pos hN.j_pos])
  have hErrorTermLe : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have hPowerComparison := hN.hundred_mul_pow_le_pow (i := 10) (j := 11) (by norm_num)
    have hHundredPLe : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right hPowerComparison (mul_nonneg hN.eventually_lam_pos.le hN.j_pos.le)
      linarith
    linarith
  have hPTranslateLe : P * K.S.translateWitt ≤ K.invLogPow 50 * K.J :=
    calc P * K.S.translateWitt ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 hLamTermNonneg
      _ = K.invLogPow 50 * K.J := by
          rw [hP, ValueContext.Admissible6.invLogPow_eq]
          field_simp
  have hEightScaledNormLe : 8 * (K.invLogPow 11 * K.J) * norm2 y.center2 ≤ K.invLogPow 10 * K.J * norm2 y.center2 := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.hundred_mul_invLogPow_le (i := 10) (j := 11) (by norm_num)) hN.j_pos.le
    linarith [ha0]
  have hErrorSumLe : 2 * (K.invLogPow 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.invLogPow 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.invLogPow 60 * K.J := by
      rw [ValueContext.Admissible6.invLogPow_eq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.j_pos.le hN.eventually_one_le_lam)
        (hN.prime_pow_real_pos 60).le
    have f2 : K.invLogPow 50 * K.J ≤ K.invLogPow 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.j_pos.le
    have hInvLogPowSixtyLe : K.invLogPow 60 * K.J ≤ K.invLogPow 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.j_pos.le
    have hHundredInvLogPowLe : 100 * (K.invLogPow 41 * K.J) ≤ K.invLogPow 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.hundred_mul_invLogPow_le (by norm_num)) hN.j_pos.le
    have hInvLogPowMulJNonneg : 0 ≤ K.invLogPow 41 * K.J := mul_nonneg (hN.errorBound_pos 41).le hN.j_pos.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, hScaledNormLe, hErrorTermLe, hPTranslateLe, hEightScaledNormLe, hErrorSumLe]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
