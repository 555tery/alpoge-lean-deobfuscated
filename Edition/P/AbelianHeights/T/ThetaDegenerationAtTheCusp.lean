/- Reading edition
Bounds theta series along complex lines by Gaussians and uses a damped lattice-sum limit
to show that theta constants of block-extended period matrices degenerate to lower-genus
theta constants and theta series as the corner goes to i∞.
-/

module
public import P.AbelianHeights.T.ThetaBlockExtensionExpansion
public import P.AbelianHeights.W.WeightedThetaSeriesDerivatives

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex Filter Topology

variable {g M : ℕ}

private theorem norm_theta_term_le_gaussian {τ : Matrix (Fin g) (Fin g) ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hY : ∀ x : Fin g → ℝ, δ * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) (z : Fin g → ℂ) {X : ℝ}
    (hX : ∀ j, |(z j).im| ≤ X) (u : Fin g → ℝ) :
    ‖thetaExpTerm τ z u‖ ≤
      Real.exp (2 * Real.pi * g * X ^ 2 / δ) * Real.exp (-(Real.pi * δ / 2) * ∑ j, u j ^ 2) := by
  rw [norm_thetaTerm, ← Real.exp_add, Real.exp_le_exp]
  have hj : ∀ j, -(u j * (z j).im) ≤ δ / 4 * u j ^ 2 + X ^ 2 / δ := fun j => by
    have h1 : -(u j * (z j).im) ≤ |u j| * X := by
      calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
        _ = |u j| * |(z j).im| := abs_mul _ _
        _ ≤ |u j| * X := mul_le_mul_of_nonneg_left (hX j) (abs_nonneg _)
    have h2 : X ^ 2 / δ = δ * (X / δ) ^ 2 := by field_simp
    have h3 : |u j| * X = δ * (|u j| * (X / δ)) := by field_simp
    rw [h2]
    rw [h3] at h1
    nlinarith [mul_nonneg hδ.le (sq_nonneg (|u j| / 2 - X / δ)), sq_abs (u j)]
  have hs : -(u ⬝ᵥ fun j => (z j).im) ≤ δ / 4 * ∑ j, u j ^ 2 + g * (X ^ 2 / δ) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_neg_distrib] at h
    simpa [dotProduct] using h
  have hPiMulLe := mul_le_mul_of_nonneg_left (hY u) Real.pi_pos.le
  have hs' := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have he : 2 * Real.pi * g * X ^ 2 / δ = 2 * Real.pi * (g * (X ^ 2 / δ)) := by ring
  rw [he]
  nlinarith

private theorem thetaSeries_line_gaussian_bound (M : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (w : Fin g → ℂ) (c : ThetaCharacteristic g M) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : ℝ, ‖thetaSeries M τ ((x : ℂ) • w) c‖ ≤ A * Real.exp (B * x ^ 2) := by
  obtain ⟨δ, hδ, hY⟩ := hτ.exists_coercive_bound
  set W := ∑ j, |(w j).im|
  set a : Fin g → ℝ := fun j => ((c.1 j : ℕ) : ℝ) / M
  set G : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * δ / 2) * ∑ j, ((n j : ℝ) + a j) ^ 2)
  have hG : Summable G := by
    refine (summable_poly_gaussian 0 (by positivity : 0 < Real.pi * δ / 2) one_ne_zero 0 a).congr
      fun n => ?_
    have h : ∑ k, (a k + 1 * (n k : ℝ)) ^ 2 = ∑ k, ((n k : ℝ) + a k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [h]
    simp [G]
  refine ⟨∑' n, G n, 2 * Real.pi * g * W ^ 2 / δ, tsum_nonneg fun n => (Real.exp_pos _).le, by positivity,
    fun x => ?_⟩
  rw [theta_eq_weightedTheta_zero, weightedThetaSeries2, weightedShiftedThetaSum, mul_comm]
  refine tsum_of_norm_bounded (hG.hasSum.mul_left (Real.exp (2 * Real.pi * g * W ^ 2 / δ * x ^ 2)))
    fun n => ?_
  simp only [multisetMonomial, Multiset.map_zero, Multiset.prod_zero, one_mul]
  have hX : ∀ j, |(((x : ℂ) • w) j + ((c.2 j : ℕ) : ℂ) / M).im| ≤ |x| * W := fun j => by
    have hImEq : (((x : ℂ) • w) j + ((c.2 j : ℕ) : ℂ) / M).im = x * (w j).im := by
      simp [Complex.div_im]
    rw [hImEq, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun k => |(w k).im|) (fun k _ => abs_nonneg _) (Finset.mem_univ j))
      (abs_nonneg _)
  refine (norm_theta_term_le_gaussian hδ hY _ hX _).trans_eq ?_
  rw [mul_pow, sq_abs]
  simp only [G]
  congr 2
  ring

private theorem tendsto_damped_sum_zero_term {θ : ℤ → ℂ} {q : ℤ → ℝ} {κ A B : ℝ} (hκ : 0 < κ)
    (hq : ∀ k : ℤ, κ * (k : ℝ) ^ 2 ≤ q k) (hQZero5 : q 0 = 0)
    (hθ : ∀ k : ℤ, ‖θ k‖ ≤ A * Real.exp (B * (k : ℝ) ^ 2)) :
    Tendsto (fun t : ℝ => ∑' k : ℤ, (Real.exp (-(Real.pi * t * q k)) : ℂ) * θ k) atTop (𝓝 (θ 0)) := by
  have hA : 0 ≤ A := by
    have h := hθ 0
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set t₀ := (|B| + 1) / (Real.pi * κ)
  have hPiKappa : 0 < Real.pi * κ := mul_pos Real.pi_pos hκ
  have ht₀ : 0 ≤ t₀ := by positivity
  have hTZeroEq : Real.pi * t₀ * κ = |B| + 1 := by
    simp only [t₀]
    field_simp
  have hsum : Summable fun k : ℤ => A * Real.exp (-(k : ℝ) ^ 2) := by
    refine ((summable_pow_mul_jacobiTheta₂_term_bound 0 (inv_pos.mpr Real.pi_pos) 0).mul_left A).congr
      fun k => ?_
    congr 1
    rw [pow_zero, one_mul]
    congr 1
    field_simp
    ring
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun t k => (Real.exp (-(Real.pi * t * q k)) : ℂ) * θ k)
    (g := fun k => if k = 0 then θ 0 else 0) hsum (fun k => ?_) ?_
  · rwa [tsum_ite_eq] at h
  · by_cases hk : k = 0
    · subst hk
      simp [hQZero5]
    · simp only [hk, ↓reduceIte]
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hqPos : 0 < q k := (mul_pos hκ (by positivity)).trans_le (hq k)
      have h1 : Tendsto (fun t : ℝ => Real.exp (-(Real.pi * t * q k))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_id.const_mul_atTop Real.pi_pos).atTop_mul_const hqPos))
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const (θ k)
  · filter_upwards [eventually_ge_atTop t₀] with t ht k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-(Real.pi * t * q k)) * ‖θ k‖
        ≤ Real.exp (-(Real.pi * t * q k)) * (A * Real.exp (B * (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hθ k) (Real.exp_pos _).le
      _ = A * Real.exp (-(Real.pi * t * q k) + B * (k : ℝ) ^ 2) := by rw [Real.exp_add]; ring
      _ ≤ A * Real.exp (-(k : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
          have h1 : Real.pi * t₀ * (κ * (k : ℝ) ^ 2) ≤ Real.pi * t * q k :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht Real.pi_pos.le) (hq k) (by positivity)
              (mul_nonneg Real.pi_pos.le (ht₀.trans ht))
          have h2 : B * (k : ℝ) ^ 2 ≤ |B| * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _)
          have h3 : Real.pi * t₀ * (κ * (k : ℝ) ^ 2) = (|B| + 1) * (k : ℝ) ^ 2 := by rw [← hTZeroEq]; ring
          nlinarith

theorem tendsto_thetaConstant_blockExtend_zero (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (w : Fin g → ℂ) (c : ThetaCharacteristic g M) :
    Tendsto (fun t : ℝ => thetaConstant M (blockExtendMatrix τ w (t * I)) (extendCharacteristic c ⟨0, hM⟩ ⟨0, hM⟩)) atTop
      (𝓝 (thetaConstant M τ c)) := by
  obtain ⟨A, B, -, -, hθ⟩ := thetaSeries_line_gaussian_bound M hτ w c
  have key := tendsto_damped_sum_zero_term (θ := fun k : ℤ => thetaSeries M τ (((k : ℝ) : ℂ) • w) c)
    (q := fun k => (k : ℝ) ^ 2) one_pos (fun k => by simp) (by simp) (fun k => hθ k)
  have h0 : thetaConstant M τ c = thetaSeries M τ ((((0 : ℤ) : ℝ) : ℂ) • w) c := by simp [thetaConstant]
  rw [h0]
  refine key.congr' ?_
  filter_upwards [eventually_siegel_block_extension hτ w] with t ht
  rw [thetaConstant_blockExtend_eq_tsum hM ht c]
  refine tsum_congr fun k => ?_
  congr 1
  · rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (-(Real.pi * t * (k : ℂ) ^ 2)) * I_sq
  · congr 2
    push_cast
    ring

theorem tendsto_scaled_thetaConstant_blockExtend_one (hM : 3 ≤ M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (w : Fin g → ℂ) (c : ThetaCharacteristic g M) :
    Tendsto (fun t : ℝ => cexp (Real.pi * t / (M : ℂ) ^ 2) *
        thetaConstant M (blockExtendMatrix τ w (t * I)) (extendCharacteristic c ⟨1, by omega⟩ ⟨0, by omega⟩)) atTop
      (𝓝 (thetaSeries M τ ((M : ℂ)⁻¹ • w) c)) := by
  obtain ⟨A, B, hA, hB, hθ⟩ := thetaSeries_line_gaussian_bound M hτ w c
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hMNeZero : (M : ℝ) ≠ 0 := by positivity
  have hm0 : 0 ≤ 1 / (M : ℝ) := by positivity
  have hm1 : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hq : ∀ k : ℤ, 1 / 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 + 2 * k / M := fun k => by
    have hy : 2 * (k : ℝ) / M * M = 2 * k := div_mul_cancel₀ _ hMNeZero
    rcases le_or_gt 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      have : 0 ≤ 2 * (k : ℝ) / M := by positivity
      nlinarith [sq_nonneg (k : ℝ)]
    · have hkLeNegOne : k ≤ -1 := by omega
      have hk' : (k : ℝ) ≤ -1 :=   by exact_mod_cast hkLeNegOne
      have hDivNonpos : 2 * (k : ℝ) / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      nlinarith [mul_nonneg (neg_nonneg.mpr hDivNonpos) (sub_nonneg.mpr hM3)]
  have hNormBound : ∀ k : ℤ, ‖thetaSeries M τ ((((k : ℝ) + 1 / M : ℝ) : ℂ) • w) c‖ ≤
      A * Real.exp (2 * B) * Real.exp (2 * B * (k : ℝ) ^ 2) := fun k => by
    refine (hθ _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
    have h1 : ((k : ℝ) + 1 / M) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 2 := by
      nlinarith [sq_nonneg ((k : ℝ) - 1 / M)]
    nlinarith
  have key := tendsto_damped_sum_zero_term (θ := fun k : ℤ => thetaSeries M τ ((((k : ℝ) + 1 / M : ℝ) : ℂ) • w) c)
    (q := fun k => (k : ℝ) ^ 2 + 2 * k / M) (by norm_num : (0 : ℝ) < 1 / 3) hq (by simp) hNormBound
  have h0 : thetaSeries M τ ((M : ℂ)⁻¹ • w) c =
      thetaSeries M τ (((((0 : ℤ) : ℝ) + 1 / M : ℝ) : ℂ) • w) c := by simp
  rw [h0]
  refine key.congr' ?_
  filter_upwards [eventually_siegel_block_extension hτ w] with t ht
  rw [thetaConstant_blockExtend_eq_tsum (by omega) ht c, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  · rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (-(Real.pi * t * ((k : ℂ) + 1 / M) ^ 2)) * I_sq
  · congr 2
    push_cast
    ring

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
