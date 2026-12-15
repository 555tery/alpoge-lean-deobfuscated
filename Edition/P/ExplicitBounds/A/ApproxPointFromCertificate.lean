/- Reading edition
Derives, from an approximation certificate at each scale, a bounded graded point whose
local reductions at all but few primes in the window lie near combinations of
approximately uniform residues, using explicit power inequalities.
-/

import P.ExplicitBounds.E.ExplicitScaleAndFrameErrorData
import P.ExplicitBounds.I.IntegerRandomFamilyApproximations
import P.Auxiliary.D.DisjointPrimeBlocksWithBoundedLog

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

def ApproxCertificateExists : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : ScaleFrameData d n)
  (j : Fin n) (z : ℝ), W.logScale ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (badLocus : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y ⌊W.logScale ^ (W.exponent3 + 5)⌋₊) ∧
    ApproxCertificate d W.degreeEstimateConstant W.exponent3 W.logExponent W.scale
      (ackermannBound2 W.scale W.sizeSet) W.spanningFamily j z (PrimeCoordinates.centeredCoord z 0) y badLocus err

def ApproxPointExists : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : ScaleFrameData d n)
  (j : Fin n) (z : ℝ), W.logScale ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y W.logPowerCutoff ∧
    d.D y ≤ (1 + W.inverseSqrtLogError) * ((j : ℕ) + 1) * ackermannBound2 W.scale W.sizeSet * z + W.degreeBudget ∧
    (B.card : ℝ) ≤ 2 * W.logScale⁻¹ ^ 3 * primeDivisors W.scale + 2 * W.scale ^ 4 ∧
    ∀ P ∈ scalePrimes W.scale, P ∉ B →
      ∃ E, NondegenerateModApprox ((P : ℕ) ^ n) (fun _ : Unit => PrimeCoordinates.centeredCoord z 0) E (W.scale⁻¹ ^ 4) ∧
        dist (A.restrictValue P y) (W.spanningFamily P E (Pi.single ((), j) 1)) ≤ W.logPowerBudget

def ApproxPointOfCertificate : Prop := ApproxCertificateExists → ApproxPointExists

namespace ScaleFrameData
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : ScaleFrameData d n)

private theorem eleven_n_add_twenty_le_log_scale : 11 * (n : ℝ) + 20 ≤ Real.log W.scale := W.hLogLarge.htLarge.2.1

private theorem twenty_le_log_scale : 20 ≤ Real.log W.scale := by
  linarith [W.eleven_n_add_twenty_le_log_scale, (n.cast_nonneg : (0 : ℝ) ≤ n)]

end ScaleFrameData

theorem approx_certificate_exists : ApproxCertificateExists := by
  intro A d n W j z hz hz'
  have ht := W.twenty_le_log_scale
  have hC : (W.logExponent : ℝ) * Real.log W.scale ≤ z :=
    (mul_le_mul_of_nonneg_right W.hLogLarge.htLarge.1 (by linarith)).trans (by rw [← sq]; exact hz)
  exact W.scaleHyp.exists_certificate W.hScaleBound29 j hC hz'
    (PrimeCoordinates.centeredCoord_nearly_uniform (by linarith [W.hLogLarge.hJLarge])
      (le_trans (sq_nonneg _) hz) 0)

private theorem sixteen_mul_pow_le {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hIndexJ : t ^ (10 * (b + 30)) ≤ J)
    (k : ℕ) (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have hSixteenLeFourth : (16 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := by gcongr
    _ = t ^ (k + 4) := by ring
    _ ≤ J := (pow_le_pow_right₀ (by linarith) hk).trans hIndexJ

private theorem cutoff_sum_bounds {J t : ℝ} {b : ℕ} {Λ : Finset ℝ}
    (hη : 0 < etaOfScale J ∧ etaOfScale J < 1 / 4) (hmem : ∀ l ∈ Λ, 0 < l ∧ PrimeCoordinates.upperWindow (etaOfScale J) l ≤ t ^ b)
    (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ ackermannBound2 J Λ ∧ ackermannBound2 J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hEtaLower, hEtaUpper⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ PrimeCoordinates.lo (etaOfScale J) l ∧ PrimeCoordinates.lo (etaOfScale J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold PrimeCoordinates.upperWindow at h1
    unfold PrimeCoordinates.lo
    exact ⟨mul_nonneg h0.le (by linarith), le_trans (by gcongr; linarith) h1⟩
  have hEtaParamBounds : 0 ≤ PrimeCoordinates.dyadicScale (etaOfScale J) ∧ PrimeCoordinates.dyadicScale (etaOfScale J) ≤ 1 := by
    unfold PrimeCoordinates.dyadicScale
    have hpos : 0 < 1 - etaOfScale J / 4 := by linarith
    have hr : 0 < (1 + etaOfScale J / 2) / (1 - etaOfScale J / 4) := by positivity
    refine ⟨Real.log_nonneg ((one_le_div hpos).2 (by linarith)), ?_⟩
    have h2 : (1 + etaOfScale J / 2) / (1 - etaOfScale J / 4) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) hEtaParamBounds.1, ?_⟩
  calc ackermannBound2 J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) hEtaParamBounds.2).trans
          (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := by gcongr
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

private theorem degree_budget_le_sq {t J κ z c x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hIndexJ : 20 ≤ J)
    (hZNonneg3 : 0 ≤ z) (hz : z ≤ 2 * J) (hKappaNonneg4 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x)
    (hx : x + 1 ≤ t) (hc : c ≤ t ^ 2) (hC : t ^ C ≤ J) (hb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by positivity), show (3 : ℝ) = √(3 ^ 2) by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have e1 : (1 + 3 / √t) * (x + 1) * κ * z ≤ 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) := by
    gcongr
    linarith
  have e2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) := by
    gcongr
  have hPowTwoBAddThree := sixteen_mul_pow_le ht hb (2 * b + 3) (by omega)
  have hPowBAddTwo := sixteen_mul_pow_le ht hb (b + 2) (by omega)
  have hPowTwoBAddFourteen := sixteen_mul_pow_le ht hb (2 * b + 14) (by omega)
  have hProductEqEightTPowJ : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have hScaledSumEq : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  nlinarith

private theorem prime_pow_div_exp_le {J z : ℝ} {n p : ℕ} (hIndexJ : 20 ≤ J)
    (ht : 11 * (n : ℝ) + 20 ≤ Real.log J) (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * ((p ^ n : ℕ) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have hJNonneg : 0 < J := by linarith
  have hNNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp' : ((p ^ n : ℕ) : ℝ) ≤ J ^ (11 * n) := by
    rw [Nat.cast_pow, pow_mul]
    gcongr
    calc (p : ℝ) ≤ 2 * J ^ 10 := hp
      _ ≤ J * J ^ 10 := by gcongr; linarith
      _ = J ^ 11 := by ring
  have hJPowLeExp : J ^ (11 * n + 5) ≤ Real.exp z := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hJNonneg, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos z), ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_pow,
    inv_inv]
  calc 2 * ((p ^ n : ℕ) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by gcongr; linarith
    _ = J ^ (11 * n + 5) := by ring
    _ ≤ Real.exp z := hJPowLeExp

private theorem error_sum_le {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b)
    (hIndexJ : t ^ (10 * (b + 30)) ≤ J) (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤
      2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have hTPowMulInvFifth : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    rw [← Nat.sub_add_cancel (show 5 ≤ b by omega), pow_add, Nat.add_sub_cancel]
    field_simp
  have k := sixteen_mul_pow_le ht hIndexJ (b + 5) (by omega)
  have hJ1 : 1 ≤ J := by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := t) (n := b + 5) (by linarith)]
  have hs : 8 * t ^ (b + 5) * e ≤ 1 :=
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := by gcongr; nlinarith
      _ = 1 := by field_simp
  have := Real.sqrt_le_one.mpr hs
  rw [hTPowMulInvFifth]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem card_filter_mul_le (S : Finset Nat.Primes) {f : Nat.Primes → ℝ}
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (h : ∑ P ∈ S, f P * Real.log (P : ℕ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * ε ≤ 2 * T := by
  have hPrimeLogNonneg : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P => Real.log_natCast_nonneg _
  calc ((S.filter fun P => ε < f P).card : ℝ) * ε
      = 2 * ((S.filter fun P => ε < f P).card • (ε * (1 / 2))) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log (P : ℕ) := by
        gcongr
        exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (PrimeBlockPartition.half_le_log_prime P.2) (by norm_num) (hf P)
    _ ≤ 2 * T := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hf P) (hPrimeLogNonneg P)).trans h

private theorem prime_mem_window_bounds {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ scalePrimes J) : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem approx_point_of_certificate : ApproxPointOfCertificate := by
  intro hL A d n W j z hz hz'
  obtain ⟨y, badLocus, err, ⟨fin, hErrBound⟩, sl⟩ := hL W j z hz hz'
  have hl := W.hLogLarge
  have ht := W.twenty_le_log_scale
  simp only [ScaleFrameData.inverseSqrtLogError, ScaleFrameData.degreeBudget, ScaleFrameData.logPowerBudget,
    ScaleFrameData.logScale] at hz ⊢
  have hJNonneg : 0 < W.scale := by linarith [hl.hJLarge]
  have hZNonneg3 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ ackermannBound2 W.scale W.sizeSet ∧ _ :=
    cutoff_sum_bounds (eta_of_scale_bounds W.scaleHyp.hLogLarge) W.scaleHyp.mem W.scaleHyp.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.scale := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith [W.eleven_n_add_twenty_le_log_scale]
  have hH := degree_budget_le_sq ht hl.hJLarge hZNonneg3 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj
    hl.htLarge.2.2 hl.hPowC hl.hPowB
  have hsum := card_filter_mul_le (scalePrimes W.scale) sl.low_digit_sum_nonneg
    (T := W.scale ^ 2) (ε := W.scale⁻¹ ^ 2)
    (by linarith [sl.height (scalePrimes W.scale), d.D_nonneg fin])
  have hLargeErrCardLe : (((scalePrimes W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) ≤
      2 * W.scale ^ 4 :=
    calc _ = (((scalePrimes W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) *
          W.scale⁻¹ ^ 2 * W.scale ^ 2 := by field_simp
      _ ≤ 2 * W.scale ^ 2 * W.scale ^ 2 := by gcongr
      _ = 2 * W.scale ^ 4 := by ring
  have hExcludedCardLe : (((scalePrimes W.scale).filter fun P : Nat.Primes => P.1 ∈ badLocus).card : ℝ) ≤
      badLocus.card := by
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun P hP => (Finset.mem_filter.1 hP).2) Subtype.val_injective.injOn
  refine ⟨y, (scalePrimes W.scale).filter fun P => P.1 ∈ badLocus ∨ W.scale⁻¹ ^ 2 < err P, fin, hErrBound,
    ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    convert h0 using 3
    ring
  · rw [Finset.filter_or]
    exact (Nat.cast_le.2 (Finset.card_union_le _ _)).trans
      (by push_cast; exact add_le_add (hExcludedCardLe.trans sl.hBadLocusCard) hLargeErrCardLe)
  · intro P hP hNotMemFilter
    simp only [Finset.mem_filter, hP, true_and, not_or, not_lt] at hNotMemFilter
    obtain ⟨h1, h2⟩ := prime_mem_window_bounds hP
    obtain ⟨E, hE, hEBound⟩ := exists_nondegenerate_approx z ((P : ℕ) ^ n)
    have hat := (hEBound hZNonneg3).trans (prime_pow_div_exp_le hl.hJLarge W.eleven_n_add_twenty_le_log_scale hz h2)
    exact ⟨E, ⟨hE, hat⟩, (sl.red P h1 h2 hNotMemFilter.1 E hE hat).trans
      (error_sum_le ht hl.hbLarge hl.hPowB (sl.low_digit_sum_nonneg P) hNotMemFilter.2)⟩

end ArithBounds
