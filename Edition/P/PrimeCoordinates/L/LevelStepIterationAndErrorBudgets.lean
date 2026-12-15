/- Reading edition
Develops an induction reducing the target size by approximate halving and bounds
accumulated approximation errors and degree costs across the resulting iterations.
-/

module

public import P.PrimeCoordinates.L.LevelStepApproximationDescent

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
open MetricCone

theorem induction_by_halving_with_error {P : ℕ → ℝ → ℝ → Prop} {Δ Z h : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ) (hh : 0 ≤ h)
    (base : ∀ r z, 10 * Δ ≤ z → z ≤ 30 * Δ → P r 1 z)
    (step : ∀ r < N, ∀ α z, 30 * Δ ≤ z → z ≤ Z → 1 - r * h ≤ α → α ≤ 1 → P r α (z / 2 + Δ) → P (r + 1) (α - h) z) :
    ∀ r ≤ N, ∀ z, 10 * Δ ≤ z → z ≤ Z → z ≤ 30 * Δ * (5 / 3) ^ r → ∃ α, 1 - r * h ≤ α ∧ α ≤ 1 ∧ P r α z := by
  intro r
  induction r with
  | zero => exact fun _ z h₁ _ h₂ => ⟨1, by simp, le_rfl, base 0 z h₁ (by simpa using h₂)⟩
  | succ r ih =>
    intro hr z h₁ h₂ h₃
    rcases le_total z (30 * Δ) with hz | hz
    · exact ⟨1, sub_le_self _ (by positivity), le_rfl, base _ z h₁ hz⟩
    · rw [pow_succ] at h₃
      obtain ⟨α, a₁, a₂, hP⟩ := ih (by omega) (z / 2 + Δ) (by linarith) (by linarith) (by linarith)
      exact ⟨α - h, by push_cast; linarith, by linarith, step r hr α z hz h₂ a₁ a₂ hP⟩

theorem eventually_mul_J_le_geometric_growth (C₁ : ℝ) : ∀ᶠ s : Sc in scaleFilter, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [eventually_le_J C₁, eventually_le_J 1, eventually_le_log 1] with s hC hIndexJ ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have hExpHalf : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr

theorem eventually_ceil_pow_bounds {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in scaleFilter, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [eventually_le_log 5] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩

def lowDigitSum (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  s.invLogPow (κ + 5) + r * (s.invLogPow (κ + 6) + 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k + s.invLogPow (κ + 5))

theorem eventually_scaled_iteration_error_le {n : ℕ} (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (lowDigitSum s κ k r + s.invLogPow (κ + 6)) ≤ √(dyadicScale s.etaOfScale) / (16 * √n * √s.t) := by
  filter_upwards [eventually_sqrt_variance_bounds, eventually_le_log ((928 * √n) ^ 2), eventually_le_log 1,
      eventually_invPowers_pos_antitone]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk hkBound7 hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.invLogPow (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.invLogPow (κ + 5) ≤ 2 * s.t ^ κ * s.invLogPow (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.invLogPow];      ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow,     mul_one]
  have h₆ : k * s.invLogPow (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.invLogPow (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(dyadicScale s.etaOfScale) + k * s.invLogPow (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(dyadicScale s.etaOfScale)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (lowDigitSum s κ k r + s.invLogPow (κ + 6)) = k * s.invLogPow (κ + 5) + k * s.invLogPow (κ + 6) +
        r * (k * s.invLogPow (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(dyadicScale s.etaOfScale) + k * s.invLogPow (κ + 5)) := by
        rw [lowDigitSum, show s.etaOfScale = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(dyadicScale s.etaOfScale) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(dyadicScale s.etaOfScale)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(dyadicScale s.etaOfScale)) := by linarith
    _ = √(dyadicScale s.etaOfScale) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))

theorem eventually_total_iteration_error_le (a : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ lowDigitSum s (a + 3) k r + r * (1 / k) * √(dyadicScale s.etaOfScale) ≤ s.invLogPow a := by
  filter_upwards [eventually_sqrt_variance_bounds, eventually_le_log 4, eventually_invPowers_pos_antitone,
      eventually_log_power_absorption 26 0 (a + 2)]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ hScaleCondition3 k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.invLogPow (a + 3) := by rw [Sc.invLogPow, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hNonneg := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.invLogPow 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.invLogPow]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.invLogPow b ≤ s.t⁻¹ * s.invLogPow (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.etaOfScale ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k ≤ 2 * 1 * s.t⁻¹ * s.invLogPow (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at hScaleCondition3
    calc lowDigitSum s (a + 3) k r + r * (1 / k) * √(dyadicScale s.etaOfScale) ≤ s.invLogPow (a + 3) + 5 *
        s.t * (s.t⁻¹ * s.invLogPow (a + 3) +
          2 * 1 * s.t⁻¹ * s.invLogPow (a + 3) + s.t⁻¹ * s.invLogPow (a + 3)) + 5 * s.t * s.invLogPow (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold lowDigitSum
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.invLogPow (a + 3) := by field_simp; ring
      _ ≤ s.invLogPow a := hScaleCondition3.trans (anti (by omega))

theorem halving_cost_le {j n z Δ q : ℝ} (hJNonneg3 : 0 ≤ j) (hj : j + 1 ≤ n) (hΔ : 0 ≤ Δ) (h₁ : z / 2 - 1 ≤ q) (h₂ : q ≤ z / 2) :
    (j + 1) * (z / 2 + Δ) + j * (z - q) + q ≤ (j + 1) * z + n * (Δ + 1) := by
  nlinarith [mul_le_mul_of_nonneg_left h₁ hJNonneg3, mul_le_mul_of_nonneg_right hj hΔ]

theorem exists_iteration_degree_exponent (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ) : ∃ M : ℕ, ∀ᶠ s : Sc in scaleFilter,
    s.lam ^ c + s.lam ^ c' + s.residueRatio * (n * (s.logSizeBound n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.residueRatio * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2 := by
  refine ⟨c + c' + 1 + 2 + 1, ?_⟩
  filter_upwards [eventually_scaled_variance_bounds, eventually_size_and_log_bounds n (C₀ := C₀) (by omega),
      eventually_mul_log_pow_le_lambda (n * ((n + 4) * C₀ + 22)) 1, eventually_mul_log_pow_le_lambda 6 1,
    eventually_mul_lambda_pow_le_J (4 * n * C₁) 1, eventually_mul_lambda_pow_le_J 1 (c + c' + 1 + 2 + 1 + 1),
        eventually_scale_pos, eventually_le_J 4]
    with s ⟨σ₀, σ⟩ ⟨hScaleParam3, hΔ, _⟩ hn h6 hC hM ⟨ht, hLe3, _⟩ hIndexJ
  have hl : 2 ≤ s.lam := ht.trans hLe3
  rw [pow_one] at hn h6 hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSizeBound n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.residueRatio * (n * (s.logSizeBound n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [add_powers_le_power_sum_succ hl c c', add_powers_le_power_sum_succ hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.residueRatio * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩

end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
