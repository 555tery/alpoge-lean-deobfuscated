/- Reading edition
Combines bounds on scale primes and the quadratic scale sum to control the Gram error for
coordinate updates with interlacing tails.
-/

import P.Arithmetic.P.PlainLimitSystemRequirements
import P.Auxiliary.D.DecomposedPairGramEstimates
import P.ExplicitBounds.P.PowerHeightArithmetic

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.ScaleApproximation.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

private theorem scale_prime_ceil_and_bounds {J : ℝ} (hIndexJ : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ ArithBounds.scalePrimes J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

private theorem coordinate_gram_error_bounds (n k t J lam L ackermannBound2 card s P : ℝ) (hn : 0 ≤ n) (hnt :
    n ≤ t) (ht : 20 ≤ t) (hIndexJ : 20 ≤ J)
    (hTPowSevenLeJ : t ^ 7 ≤ J) (hL : 0 ≤ L) (hLLeLam : L ≤ lam)
    (hAckermannEstimate : |ackermannBound2 - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (hKNonneg9 : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * ackermannBound2) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * ackermannBound2) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have hJPos : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hInvTSqNonneg : 0 ≤ t⁻¹ ^ 2 := by positivity
  have hInvTSqBound : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL hLLeLam 2
  rw [abs_le] at hAckermannEstimate
  have hInvTSqMulLSqBound : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right hInvTSqBound (sq_nonneg L)
  have hAckermannBoundNonneg : 0 ≤ ackermannBound2 := by nlinarith [sq_nonneg L]
  have hAckermannBoundLe : ackermannBound2 ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have hXNonneg : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have hCardAddOneBound : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hCardAddOneBound 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with hQDef
  have hQNonneg : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX hXNonneg (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have hLowerJPowSeven : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) hIndexJ 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have hTPowSevenMulBound : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right hTPowSevenLeJ (sq_nonneg J)
      nlinarith
    have hScaledJCubeLePowTen : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have hNLamSqNonneg : 0 ≤ n * lam ^ 2 := by positivity
  have hFactorQDivP : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [hQDef]; ring
  have hQDivPBound : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have hNLamSqMulRatioBound : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left hQDivPBound hNLamSqNonneg
  have T1 : t⁻¹ ^ 2 * (n * ackermannBound2) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAckermannBoundLe hn) hInvTSqNonneg
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have hNLamSqMulRatioNonneg : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg hNLamSqNonneg (div_nonneg hQNonneg P0.le)
  rw [hFactorQDivP]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * ackermannBound2) := mul_nonneg hInvTSqNonneg (mul_nonneg hn hAckermannBoundNonneg)
    linarith
  · linarith

theorem coordinate_update_reduction : coordinateUpdateReduction := by
  intro baseParam A d n W
  have hB := W.explicitBounds
  have hT := W.scaleHyp
  have hIndexJ : (0 : ℝ) ≤ W.J := by linarith [hB.hJLarge]
  have hη := eta_of_scale_bounds hT.hLogLarge
  obtain ⟨𝒥, hFamily, -⟩ := hT.spanningFamily
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ PrimeCoordinates.upperWindow (etaOfScale W.t) x ≤ ((ceilLogPow W.b W.t : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast log_pow_le_ceil)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k hPowNeZero ha hk
    obtain ⟨hc, h1, h2⟩ := scale_prime_ceil_and_bounds hIndexJ hP
    obtain ⟨zeta, hζ⟩ := hFamily P h1 h2
    have hTwoKAddEightLeP : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := baseParam hPowNeZero a ha k (P : ℕ) (A.res P) (etaOfScale W.t) W.Λ (𝒥 P h1 h2) ((ceilLogPow W.b W.t :
        ℕ) : ℝ) zeta hη.1 hη.2
      hl hTwoKAddEightLeP
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.hJLarge; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((ceilLogPow W.b W.t : ℕ) : ℝ) ^ 2 := by positivity
    have hWeightedProductBound : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((ceilLogPow W.b W.t : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((ceilLogPow W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.coordinateGramError k (∑ q, (a q : ℝ)) = etaOfScale W.t * (n * ackermannBound2 W.t W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((ceilLogPow W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl hWeightedProductBound) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ W.t := hB.htLarge.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hTwentyLeT : (20 : ℝ) ≤ W.t := by linarith
    have hTPowSevenLeJ : W.t ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.hbLarge; omega)) hB.hPowB
    have hL : 0 < W.t ^ W.b := by positivity
    have hsq := quadratic_scale_sum_approx (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * W.t ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := coordinate_gram_error_bounds n k W.t W.J ((ceilLogPow W.b W.t : ℕ) : ℝ) (W.t ^ W.b) (ackermannBound2 W.t W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) hTwentyLeT hB.hJLarge hTPowSevenLeJ hL.le log_pow_le_ceil hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end ArithmeticCore.E.ScaleApproximation.Setup2
