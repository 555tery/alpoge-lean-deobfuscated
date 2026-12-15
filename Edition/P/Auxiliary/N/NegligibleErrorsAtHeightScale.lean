/- Reading edition
Compares powers of the growth parameter, bounds logarithmic and cubic errors relative to
λ²J, and proves convergence of normalized rounded radii.
-/

module

public import P.Auxiliary.L.LevelWitnessModelInstance

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

theorem tendsto_lambda_real_atTop : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_lambda_atTop.mono_left R.hU)

theorem eventually_scale_bounds2 : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ (S.lam i : ℝ) ∧ 1 ≤ R.J i ∧ (S.lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ) :=
  (S.tendsto_lambda_real_atTop.eventually_ge_atTop 1).and
    ((GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1).and (S.eventualGrowthBound.filter_mono R.hU))

theorem eventually_pos_lam_sq_mul_J : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [S.eventually_scale_bounds2] with i ⟨hl, hIndexJ, _⟩
  positivity

theorem _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm.GrowthScale.eventually_mul_rpow_le_mul_rpow (R : GrowthScale) (K : ℝ) {s t ε : ℝ} (h : s < t) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * R.J i ^ t := by
  have lim : Tendsto (fun i => K * R.J i ^ (-(t - s))) (R.U : Filter ℕ) (𝓝 (K * 0)) :=
    ((tendsto_rpow_neg_atTop (sub_pos.2 h)).comp GrowthScale.tendsto_scale_atTop).const_mul K
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hε, GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  have e : R.J i ^ s = R.J i ^ (-(t - s)) * R.J i ^ t := by rw [← Real.rpow_add hIndexJ]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hIndexJ.le t)

theorem eventually_rpow_le_height_scale (K : ℝ) {s ε : ℝ} (h : s < 1) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [R.eventually_mul_rpow_le_mul_rpow K h hε, S.eventually_scale_bounds2] with i hi ⟨hl, hIndexJ, _⟩
  rw [Real.rpow_one] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl)) hε.le)

theorem eventually_radius_log_le_height_scale {C B a ε : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R.J i ^ (1 / 2 : ℝ) →
      C * ρ * Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.eventually_rpow_le_height_scale (C * (8 * (2 + B * a) ^ (1 / 8 : ℝ))) (s := 3 / 4) (by norm_num) hε, S.eventually_scale_bounds2]
    with i hi ⟨hl, hIndexJ, hLamBound10⟩ ρ h0 hρ
  have hJPos : 0 < R.J i := by positivity
  have hRhoLe : ρ * (S.lam i * R.J i) ≤ R.J i ^ (2 : ℝ) := calc
    _ ≤ R.J i ^ (1 / 2 : ℝ) * (R.J i ^ (1 / 2 : ℝ) * R.J i ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
      gcongr
      exact hLamBound10.trans (Real.rpow_le_rpow_of_exponent_le hIndexJ (by norm_num))
    _ = _ := by rw [← Real.rpow_add hJPos, ← Real.rpow_add hJPos]; norm_num
  have arg : 2 + ρ * B * (a * (S.lam i * R.J i)) ≤ (2 + B * a) * R.J i ^ (2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hRhoLe (mul_nonneg hB ha)
    have := Real.one_le_rpow hIndexJ zero_le_two
    linarith
  have log : Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤
      8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ) := by
    refine (Real.log_le_log (by positivity) arg).trans ((Real.log_le_rpow_div (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 8)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hJPos.le]
    norm_num
    ring
  refine le_trans ?_ hi
  calc _ ≤ C * R.J i ^ (1 / 2 : ℝ) * (8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ)) :=
        mul_le_mul (by gcongr) log (Real.log_nonneg (by
          have : 0 ≤ ρ * B * (a * (S.lam i * R.J i)) := by positivity
          linarith)) (by positivity)
    _ = _ := by
      rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add hJPos]
      ring

theorem eventually_cubic_log_le_height_scale {C e ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, 0 ≤ r → r ≤ e * S.lam i →
      C * r ^ 3 * Real.log (2 * r) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.eventually_rpow_le_height_scale (C * (2 * e ^ 4)) (s := 1 / 5) (by norm_num) hε, S.eventually_scale_bounds2]
    with i hi ⟨hl, hIndexJ, hLamBound10⟩ r h0 hr
  have pow : (S.lam i : ℝ) ^ 4 ≤ R.J i ^ (1 / 5 : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hLamBound10 4).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_trans ?_ hi
  calc _ ≤ C * r ^ 3 * (2 * r) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
    _ = C * (2 * r ^ 4) := by ring
    _ ≤ C * (2 * (e * S.lam i) ^ 4) := by gcongr
    _ = C * (2 * e ^ 4) * (S.lam i : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr

theorem tendsto_normalized_rounded_radius (a : ℝ≥0) :
    Tendsto (fun i => ((max 1 ⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 a) := by
  have up : Tendsto (fun i => (a : ℝ) + (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 (a + 0)) :=
    S.tendsto_lambda_real_atTop.inv_tendsto_atTop.const_add _
  rw [add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_ <;>
    filter_upwards [S.eventually_scale_bounds2] with i ⟨hl, _, _⟩
  · rw [le_div_iff₀ (by positivity), Nat.cast_max]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  · have h0 : (0 : ℝ) ≤ a * S.lam i := by positivity
    rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity), Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one h0).le

theorem eventually_le_mul_lambda_of_tendsto {f : ℕ → ℝ} {c c' : ℝ} (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 c))
    (hc : c < c') : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ c' * S.lam i := by
  filter_upwards [h.eventually_le_const hc, S.eventually_scale_bounds2] with i hi ⟨hl, _, _⟩
  rwa [div_le_iff₀ (by positivity)] at hi

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
