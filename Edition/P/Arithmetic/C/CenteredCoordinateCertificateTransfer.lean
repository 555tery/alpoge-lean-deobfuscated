/- Reading edition
Constructs centered-coordinate certificates and converts them into modular approximations
by counting primes with excessive error and bounding the remaining reduction errors.
-/

import P.Arithmetic.P.PlainLimitSystemRequirements
import P.ExplicitBounds.P.PowerHeightArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.ScaleApproximation.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

theorem centered_coordinate_certificates : centeredCoordinateCertificates := by
  intro A d n W j z hz hz'
  have hB := W.explicitBounds
  have hTwentyLeT2 : (20 : ℝ) ≤ W.t := by
    have := hB.htLarge.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : W.t ^ 2 = W.t * W.t := sq _
  have hTMulBound := mul_le_mul_of_nonneg_right hB.htLarge.1 (by linarith : (0 : ℝ) ≤ W.t)
  have hC : (W.C : ℝ) * W.t ≤ z := by linarith
  have hJNonneg : (0 : ℝ) ≤ W.J := by linarith [hB.hJLarge]
  have hZNonneg3 : 0 ≤ z := by nlinarith
  exact W.scaleHyp.exists_certificate W.hA j hC hz' (PrimeCoordinates.centeredCoord_nearly_uniform hJNonneg hZNonneg3 0)

theorem sixteen_mul_pow_le_scale {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have hSixteenLeTFourth : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right hSixteenLeTFourth (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem quadratic_scale_sum_bounds {t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < etaOfScale t ∧ etaOfScale t < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ PrimeCoordinates.upperWindow (etaOfScale t) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ ackermannBound2 t Λ ∧ ackermannBound2 t Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hEtaLower, hEtaUpper⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ PrimeCoordinates.lo (etaOfScale t) l ∧ PrimeCoordinates.lo (etaOfScale t) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold PrimeCoordinates.upperWindow at h1
    unfold PrimeCoordinates.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have hDyadicScaleBounds : 0 ≤ PrimeCoordinates.dyadicScale (etaOfScale t) ∧ PrimeCoordinates.dyadicScale (etaOfScale t) ≤ 1 := by
    unfold PrimeCoordinates.dyadicScale
    have hpos : 0 < 1 - etaOfScale t / 4 := by linarith
    have hr1 : 1 ≤ (1 + etaOfScale t / 2) / (1 - etaOfScale t / 4) := by
      rw [one_le_div hpos]; linarith
    have hEtaRatioLeTwo : (1 + etaOfScale t / 2) / (1 - etaOfScale t / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + etaOfScale t / 2) / (1 - etaOfScale t / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) hDyadicScaleBounds.1, ?_⟩
  calc ackermannBound2 t Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) hDyadicScaleBounds.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

theorem certificate_height_le_sq {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hIndexJ : 20 ≤ J) (hZNonneg3 : 0 ≤ z)
    (hz : z ≤ 2 * J) (hKappaNonneg2 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (hPowCLe : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have hThreeLeSqrtT : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hThreeLeSqrtT
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ hKappaNonneg2 (by positivity)
  have hProductBound := mul_le_mul e2 hz hZNonneg3 (by positivity)
  have hTPowMulLeTPowJ : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left hPowCLe (by positivity)
  have hReplaceCZeroByTSq : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hScaledSumBound : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hTPowMulLeTPowJ hReplaceCZeroByTSq) (by positivity)
  have hProductEqEightTPowJ : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have hScaledSumEq : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have hTwoBAddThreePowMulJ := mul_le_mul_of_nonneg_right (sixteen_mul_pow_le_scale ht hpb (2 * b + 3) (by omega)) hJNonneg
  have hBAddTwoPowMulJ := mul_le_mul_of_nonneg_right (sixteen_mul_pow_le_scale ht hpb (b + 2) (by omega)) hJNonneg
  have hTwoBAddFourteenPow := sixteen_mul_pow_le_scale ht hpb (2 * b + 14) (by omega)
  have hJLeSq : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem large_error_card_mul_le (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (PrimeBlockPartition.half_le_log_prime P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

theorem card_le_twice_fourth_power {c J : ℝ} (hIndexJ : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

theorem modular_error_le_inv_fourth {J t z : ℝ} {n p : ℕ} (hIndexJ : 20 ≤ J) (hLogBound28 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t)
    (hz : t ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have hJNonneg : 0 < J := by linarith
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hExpLogJ : Real.exp (Real.log J) = J := Real.exp_log hJNonneg
  have hCastPPowLeJPow : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have hTwiceJTenthLeJEleventh : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) hTwiceJTenthLeJEleventh n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, hExpLogJ]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ t * t :=
            mul_le_mul (by linarith) hLogBound28 (Real.log_nonneg (by linarith)) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

theorem certificate_reduction_error_bound {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have hTPos : 0 < t := by linarith
  have hTPowMulInvFifth : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have hBAddFivePow := sixteen_mul_pow_le_scale ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have hIndexJ : 1 ≤ J := by linarith
  have hJLeSq : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have hSqrtErrorLeOne : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [hTPowMulInvFifth]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem coordinate_approx_of_certificates : certificateToCoordinateApprox := by
  intro relativeDegreeError A d n W j z hz hz'
  obtain ⟨y, badLocus, err, ⟨fin, shiftedStep⟩, sl⟩ := relativeDegreeError W j z hz hz'
  have hB := W.explicitBounds
  simp only [Setup2.relativeDegreeError, Setup2.additiveDegreeError, Setup2.reductionError, Setup2.stepRadius]
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTwentyLeT : (20 : ℝ) ≤ W.t := by linarith [hB.htLarge.2.1]
  have hJNonneg : 0 < W.J := by linarith [hB.hJLarge]
  have hZNonneg3 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ ackermannBound2 W.t W.Λ ∧ ackermannBound2 W.t W.Λ ≤ 2 * W.t ^ 2 * W.t ^ (2 * W.b) :=
    quadratic_scale_sum_bounds (by linarith) (eta_of_scale_bounds W.scaleHyp.hLogLarge) W.scaleHyp.mem W.scaleHyp.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ W.t := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.htLarge.2.1]
  have hH := certificate_height_le_sq hTwentyLeT hB.hbLarge hB.hJLarge hZNonneg3 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.htLarge.2.2
    hB.hPowC hB.hPowB
  have hD := d.D_nonneg fin
  have hsum : ∑ P ∈ ArithBounds.scalePrimes W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (ArithBounds.scalePrimes W.J)]
  have hM2 := card_le_twice_fourth_power hJNonneg (large_error_card_mul_le (ArithBounds.scalePrimes W.J) err
      sl.low_digit_sum_nonneg (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((ArithBounds.scalePrimes W.J).filter fun P : Nat.Primes => P.1 ∈ badLocus).card : ℝ) ≤ badLocus.card := by
    have hsub : ((ArithBounds.scalePrimes W.J).filter fun P : Nat.Primes => P.1 ∈ badLocus).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        badLocus := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (ArithBounds.scalePrimes W.J).filter fun P => P.1 ∈ badLocus ∨ W.J⁻¹ ^ 2 < err P, fin, shiftedStep, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have hTPowMulEq : W.t ^ W.b * W.t ^ W.C = W.t ^ (W.b + W.C) := by ring
    have hTPowSquareEq : (W.t ^ (W.b + 5)) ^ 2 = W.t ^ (2 * W.b + 10) := by ring
    rw [hTPowMulEq, hTPowSquareEq] at h0
    exact h0
  · have hsub : ((ArithBounds.scalePrimes W.J).filter fun P => P.1 ∈ badLocus ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((ArithBounds.scalePrimes W.J).filter fun P : Nat.Primes =>
            P.1 ∈ badLocus) ∪ ((ArithBounds.scalePrimes W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((ArithBounds.scalePrimes W.J).filter fun P => P.1 ∈ badLocus ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((ArithBounds.scalePrimes W.J).filter fun P : Nat.Primes => P.1 ∈ badLocus).card : ℝ) +
          (((ArithBounds.scalePrimes W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.hBadLocusCard]
  · intro P hP hPNotMemBad
    have hnot : ¬ (P.1 ∈ badLocus ∨ W.J⁻¹ ^ 2 < err P) := fun h => hPNotMemBad (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    have hPInterval := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1 : W.J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 hPInterval.1
    have h2 : ((P : ℕ) : ℝ) ≤ 2 * W.J ^ 10 := (Nat.le_floor_iff (by positivity)).1 hPInterval.2
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, hENondegenerate, hPairBound⟩ := exists_nondegenerate_approx z ((P : ℕ) ^ n)
    have hResultBound := (hPairBound hZNonneg3).trans (modular_error_le_inv_fourth hB.hJLarge hB.hLogJLe2 hB.htLarge.2.1 hz h2)
    refine ⟨E, by unfold ArithBounds.NondegenerateModApprox; exact ⟨hENondegenerate, hResultBound⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E hENondegenerate hResultBound).trans
      (certificate_reduction_error_bound hTwentyLeT hB.hbLarge hB.hPowB (sl.low_digit_sum_nonneg P) hnot.2)

end ArithmeticCore.E.ScaleApproximation.Setup2
