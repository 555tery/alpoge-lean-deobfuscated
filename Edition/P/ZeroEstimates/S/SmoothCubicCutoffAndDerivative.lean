/- Reading edition
Defines a cubic cutoff built from the positive part of one minus an exponential, computes
its derivative, and proves continuity, vanishing below the threshold, explicit bounds,
monotonicity, and translation invariance.
-/

module

public import Mathlib

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

noncomputable def cutoff (T v : ℝ) : ℝ :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

noncomputable def cutoffDeriv (T v : ℝ) : ℝ :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem hasDerivAt_max_pow_three (z : ℝ) :
    HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max z 0 ^ 2) z := by
  have hCubeDeriv : ∀ y ≠ (0 : ℝ), HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max y 0 ^ 2) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have hEqZero : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds h] with z hz
        simp [max_eq_right hz.le]
      rw [max_eq_right h.le]
      simpa using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hEqZero
    · have hEqZero : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun z => z ^ 3 := by
        filter_upwards [eventually_gt_nhds h] with z hz
        simp [max_eq_left hz.le]
      rw [max_eq_left h.le]
      convert (hasDerivAt_pow 3 y).congr_of_eventuallyEq hEqZero using 1
  rcases eq_or_ne z 0 with rfl | hz
  · exact hasDerivAt_of_hasDerivAt_of_ne hCubeDeriv (by fun_prop) (by fun_prop)
  · exact hCubeDeriv z hz

theorem hasDerivAt_cutoff (T v : ℝ) : HasDerivAt (cutoff T) (cutoffDeriv T v) v := by
  have hExpDeriv : HasDerivAt (fun v => 1 - rexp (T - v)) (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  convert ((hasDerivAt_max_pow_three _).comp v hExpDeriv).const_mul 4 using 1
  · ext w
    simp [cutoff, Function.comp]
  · simp only [cutoffDeriv]
    ring

theorem continuous_cutoff (T : ℝ) : Continuous (cutoff T) := by
  unfold cutoff
  fun_prop

theorem continuous_cutoffDeriv (T : ℝ) : Continuous (cutoffDeriv T) := by
  unfold cutoffDeriv
  fun_prop

theorem cutoff_eq_zero_of_le {T v : ℝ} (h : v ≤ T) : cutoff T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [cutoff, max_eq_right h1]

theorem cutoffDeriv_eq_zero_of_le {T v : ℝ} (h : v ≤ T) : cutoffDeriv T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [cutoffDeriv, max_eq_right h1]

theorem max_one_sub_exp_bounds (T v : ℝ) :
    0 ≤ max (1 - rexp (T - v)) 0 ∧ max (1 - rexp (T - v)) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [Real.exp_pos (T - v)]) zero_le_one⟩

theorem cutoff_nonneg_le_four (T v : ℝ) : 0 ≤ cutoff T v ∧ cutoff T v ≤ 4 := by
  obtain ⟨h0, h1⟩ := max_one_sub_exp_bounds T v
  have h3 : max (1 - rexp (T - v)) 0 ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by unfold cutoff; positivity, by unfold cutoff; linarith⟩

theorem cutoffDeriv_nonneg_le (T v : ℝ) :
    0 ≤ cutoffDeriv T v ∧ cutoffDeriv T v ≤ 12 * rexp (T - v) := by
  obtain ⟨h0, h1⟩ := max_one_sub_exp_bounds T v
  have h2 : max (1 - rexp (T - v)) 0 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he := Real.exp_pos (T - v)
  refine ⟨by unfold cutoffDeriv; positivity, ?_⟩
  unfold cutoffDeriv
  nlinarith

theorem cutoff_diff_nonneg_le {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ cutoff t v - cutoff t' v ∧ cutoff t v - cutoff t' v ≤ 12 * rexp (t' - v) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := Real.exp_le_exp.2 (by linarith)
  have hα : 0 < α := Real.exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hBNonneg : 0 ≤ b := le_max_right _ _
  have hALeOne : a ≤ 1 := max_le (by linarith) zero_le_one
  have hba : b ≤ a := max_le_max (by linarith) le_rfl
  have hab : a - b ≤ β - α := by
    rcases le_or_gt 0 (1 - β) with h1 | h1
    · have : b = 1 - β := max_eq_left h1
      have : a = 1 - α := max_eq_left (by linarith)
      linarith
    · have : b = 0 := max_eq_right h1.le
      have : a ≤ max (β - α) 0 := max_le_max (by linarith) le_rfl
      have : max (β - α) 0 = β - α := max_eq_left (by linarith)
      linarith
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have hCubeDiff : a ^ 3 - b ^ 3 ≤ 3 * (a - b) := by
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hba)]
  have hmono : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hBNonneg hba 3
  simp only [cutoff]
  constructor <;> nlinarith

theorem cutoff_shift_eq (T u : ℝ) : cutoff T (u + T) = cutoff 0 u := by
  simp only [cutoff]
  ring_nf

theorem cutoffDeriv_shift_eq (T u : ℝ) : cutoffDeriv T (u + T) = cutoffDeriv 0 u := by
  simp only [cutoffDeriv]
  ring_nf

end ZeroEstimates
