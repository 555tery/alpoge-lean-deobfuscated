/- Reading edition
Bounds Q¹⁹ by a dyadic power, controls twice its square by Q⁵⁰, and bounds the doubled
exponent by 38Q.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

theorem nat_lt_two_pow_self : ∀ x : ℕ, x < 2 ^ x
  | 0 => Nat.one_pos
  | x + 1 => by
    have h := nat_lt_two_pow_self x
    rw [pow_succ]
    linarith

theorem pow_le_two_pow_log (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) Q).le 19

theorem two_pow_log_le_pow_fifty {Q : ℕ} (hQ : 16 ≤ Q) : 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  have h3 : 2 * (19 * (Nat.log 2 Q + 1)) = (Nat.log 2 Q + 1) * 38 := by ring
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [h3, pow_mul]
    _ ≤ (2 * Q) ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h1 38)
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 50 := by ring

theorem twice_dyadic_exponent_le {Q : ℕ} (hQ : 1 ≤ Q) : 2 * (19 * (Nat.log 2 Q + 1)) ≤ 38 * Q := by
  have h : Nat.log 2 Q < Q := (nat_lt_two_pow_self _).trans_le (Nat.pow_log_le_self 2 (by omega))
  omega

theorem fixedPointLattice_holds : FixedPointLatticeReduction := by
  intro hScaling hFiltration hLocalShift hStageRed hSecondary A d n ι _ _ K dep τ hN hS R q m hG
  unfold NegLocalFiltrationValueUpperBound
  intro y e hyMem he hNorm
  have hML : BoundedFiltrationLaws K := hFiltration K hN
  obtain ⟨hOffSpec, -, -⟩ := hLocalShift K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := hOffSpec
  obtain ⟨-, -, -, -, hPatchRelation, -, -, hPatchPair, -⟩ := hScaling.patchState
  have hBound : HasBoundedFibers.HasIndependentInvariantApprox K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    have h := hPatchPair K.S R.I R.F g⁻¹ y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) 1 hNorm
      (hStageRed K dep τ hN hS R q m g hoff)
    rwa [inv_inv] at h
  have hQLog := pow_le_two_pow_log K.Q
  have hPowLe := two_pow_log_le_pow_fifty (le_trans (by norm_num) hN.Q_lower_bound)
  have hLogLe := twice_dyadic_exponent_le (le_trans (by norm_num) hN.Q_lower_bound)
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hQLog hPowLe hLogLe
  have hQPowLe : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hQLog
  have hTwoPowLe : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hPowLe
  have hKLe : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hLogLe
  have hSqrtPow : Real.sqrt 2 ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hMove := hML.mv g y hyMem.1
  have hMovedSandwich : K.TowerSandwichBounds (g • y) := hMove.2.2.2.2 hyMem
  have hY : 0 ≤ norm2 y.center2 := normOf_nonneg _
  have hSBound : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.depth5 :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans hPowLe)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.depth5 := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.rho_one_le_and_coe
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.d_zero_pos.le (one_le_mul_of_one_le_of_one_le (hN.one_le_lam_pow 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.depth5 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.sizeLogCost.trans (div_le_self hN.j_pos.le (hN.one_le_lam_pow 60))).trans hN.low.2.2.1).trans hX
  have hSSqBound : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.depth5 : ℝ) ^ 2) ≤ K.S.Db :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.depth5 : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right hTwoPowLe (by linarith [hN.d_zero_pos])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.Db := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.levelBounds3 < K.S.W.card := by
    apply hN.lt_card_of_le_q_pow_mul_mu
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.hundred_mul_q_pow_le_of_lt_real (i := 1) (j := 10) (by norm_num)
      have a2 := hN.hundred_mul_q_pow_le_of_lt_real (i := 10) (j := 60) (by norm_num)
      have a3 := hN.one_le_lam_pow 10
      rw [pow_one] at a1
      linarith [hN.qpow_pos]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.levelBounds3 ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.levelBounds3.2.1 hN.levelBounds3.1 (by positivity)
    have hScaledLower := mul_le_mul_of_nonneg_right e1 hN.mu_nonneg
    linarith [hN.one_le_mu]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.prime_pow_real_pos 8).le hN.eventually_lam_pos.le) hN.j_pos.le
  have ha' : 0 ≤ K.invLogPow 60 * K.J := mul_nonneg (hN.errorBound_pos 60).le hN.j_pos.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_pos.le (hN.prime_pow_real_pos 60).le
  have main : -localFiltrationValue d q (R.point2 q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.invLogPow 60 * K.J)) * norm2 (g • y).center2 +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.invLogPow 60 * K.J)) * (e + K.S.translateWitt) +
        K.J / (K.Q : ℝ) ^ 60 :=
    hPatchRelation K.S R.I _ _ _ _ (hSecondary K dep τ hN hS R q m hG) ha ha' hμ hN.levelBounds3.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ hMovedSandwich.1 hMovedSandwich.2.1 hMovedSandwich.2.2 hSBound hSSqBound hBound he hcard
  rw [hSqrtPow, hMove.2.1] at main
  have hvol : (A.pl q).volume3 (R.point2 q m) = 0 := ((A.pl q).center_properties ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hVolZero : (A.pl q).volume3 (g • R.point2 q m) = 0 := (A.height_smul_origin_fixed q g _).1.trans hvol
  have hInvariant : localFiltrationValue d q (g • R.point2 q m) (g • y) = localFiltrationValue d q (R.point2 q m) y :=
    (hScaling.exact.t1 A d q g (R.point2 q m)).2.2.1 y hyMem.1
  have hExact := (hScaling.exact.t2 A d q (g • R.point2 q m) (R.point2 q m) hVolZero hvol).2.1 (g • y)
  rw [hMove.2.1] at hExact
  have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hMLogQLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.xs2.1])
  have hScaledLEq : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.invLogPow 11 * K.J := by
    have h1 := ValueContext.Admissible6.l_mul_inv_log_pow (K := K) 0
    have h2 := hN.q_pow_mul_inv_log_pow_of_eq_add (a := 2) (i := 11) (j := 13) rfl
    rw [ValueContext.Admissible6.inv_log_pow_zero] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.invLogPow 13) * K.J := by rw [h1]; ring
      _ = 2 * K.invLogPow 11 * K.J := by rw [h2]
  have hLogDist : Real.log (q : ℕ) * (norm2 y.center2 * dist (g • R.point2 q m) (R.point2 q m)) ≤ 2 * K.invLogPow 11 * K.J * norm2 y.center2 :=
    calc Real.log (q : ℕ) * (norm2 y.center2 * dist (g • R.point2 q m) (R.point2 q m))
        ≤ Real.log (q : ℕ) * (norm2 y.center2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) hLogQNonneg
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm2 y.center2 := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm2 y.center2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMLogQLeL
            (mul_nonneg (by positivity) hN.eventually_lam_pos.le)) hY
      _ = 2 * K.invLogPow 11 * K.J * norm2 y.center2 := by rw [hScaledLEq]
  have s1 : -localFiltrationValue d q (R.point2 q m) y ≤ -localFiltrationValue d q (R.point2 q m) (g • y) + 2 * K.invLogPow 11 * K.J * norm2 y.center2 := by
    have := (abs_le.1 hExact).1
    rw [hInvariant] at this
    linarith
  have hQNeZero : (K.Q : ℝ) ≠ 0 := hN.qpow_pos.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.invLogPow 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.prime_pow_real_pos 19) hQPowLe
      _ = K.invLogPow 11 * K.J := by
          rw [ValueContext.Admissible6.inv_log_pow_eq_div]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.invLogPow 60 * K.J) + 2 * K.invLogPow 11 * K.J) * norm2 y.center2 ≤
      K.invLogPow 10 * K.J * norm2 y.center2 := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.hundred_mul_inv_log_pow_le_of_lt (i := 11) (j := 60) (by norm_num)
    have a2 := hN.hundred_mul_inv_log_pow_le_of_lt (i := 10) (j := 11) (by norm_num)
    have a3 : K.invLogPow 60 * K.J ≤ K.invLogPow 11 * K.J := mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.j_pos.le
    have hHundredLe : 100 * (K.invLogPow 11 * K.J) ≤ K.invLogPow 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.j_pos.le
    have hInvLog := hN.errorBound_pos 11
    nlinarith [hN.j_pos]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.invLogPow 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.eventually_lam_pos hN.j_pos
    have hSumLe : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.invLogPow 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.invLogPow 60 ≤ K.lam := (hN.errorBound_antitone (Nat.zero_le 60)).trans_eq ValueContext.Admissible6.inv_log_pow_zero
      have f2 : K.invLogPow 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.j_pos.le
      have hCombined3 : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.one_le_lam_pow 8)
      linarith
    have hFourK : 4 * ((2 * k : ℕ) : ℝ) ≤ 152 * K.Q := by linarith
    have hPowNine : 456 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 11 := by
      have g1 := hN.hundred_mul_q_pow_le_of_lt_real (i := 9) (j := 10) (by norm_num)
      have g2 := hN.hundred_mul_q_pow_le_of_lt_real (i := 10) (j := 11) (by norm_num)
      have hPowBound := hN.prime_pow_real_pos 9
      linarith
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.invLogPow 60 * K.J))
        ≤ (152 * K.Q) * (3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J)) :=
          mul_le_mul hFourK hSumLe (by positivity) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam * K.J) := mul_le_mul_of_nonneg_right hPowNine hP.le
      _ = (K.Q : ℝ) ^ 11 * K.lam * K.J := by ring
  have hB0 : 0 ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.invLogPow 60 * K.J)) := by positivity
  have c2 := mul_le_mul_of_nonneg_right hB he
  have hTotalBound : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.invLogPow 60 * K.J)) * K.S.translateWitt ≤ K.invLogPow 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.invLogPow 60 * K.J)) * K.S.translateWitt
        ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.invLogPow 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.tr.1 hB0
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.invLogPow 49 * K.J := by
          rw [ValueContext.Admissible6.inv_log_pow_eq_div]
          field_simp
  have hFinalBound : K.invLogPow 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.invLogPow 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.invLogPow 60 * K.J := by
      rw [ValueContext.Admissible6.inv_log_pow_eq_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.j_pos.le hN.eventually_one_le_lam) (hN.prime_pow_real_pos 60).le
    have f2 : K.invLogPow 49 * K.J ≤ K.invLogPow 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.j_pos.le
    have hCombined3 : K.invLogPow 60 * K.J ≤ K.invLogPow 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.j_pos.le
    have hHundredInvLogPowLe : 100 * (K.invLogPow 41 * K.J) ≤ K.invLogPow 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.hundred_mul_inv_log_pow_le_of_lt (by norm_num)) hN.j_pos.le
    have hInvLogPowMulJNonneg : 0 ≤ K.invLogPow 41 * K.J := mul_nonneg (hN.errorBound_pos 41).le hN.j_pos.le
    linarith
  linarith [main, s1, c1, c2, hTotalBound, hFinalBound]

end ArithmeticCore.E.InfiniteDepthScaling
