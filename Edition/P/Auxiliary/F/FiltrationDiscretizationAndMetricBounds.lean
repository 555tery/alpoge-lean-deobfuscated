/- Reading edition
Uses telescoping sums to bound discretization errors for filtration integrals and derives
distance estimates for translation, degree, and truncation in unit dimension.
-/

module

public import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

theorem sum_Ioc_succ (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem sum_Ioc_sub_succ (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ, ih]
    push_cast
    ring_nf

theorem integral_sub_right_sum_bound {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (distBound2 : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (distBound2 s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [sum_Ioc_succ, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem SupportedIn.mono {x : Filtration2 L} {R R' : ℝ} (h : SupportedIn x R) (le : R ≤ R') : SupportedIn x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem SupportedIn.smul {x : Filtration2 L} {R : ℝ} (h : SupportedIn x R) (ξ : ℝ≥0) : SupportedIn (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul2, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => step_const_of_le (by simpa using ha), fun a ha => step_const_of_lt ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [smul_step_of_ne_zero hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem SupportedIn.truncate_eq_self {x : Filtration2 L} {R : ℝ≥0} (h : SupportedIn x R) : x.truncate2 R = x := by
  ext a
  rw [step_truncate]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem SupportedIn.norm_le_of_boundedBy {x : Filtration2 L} {R : ℝ} (h : SupportedIn x R) (hR : 0 ≤ R) (hm :
    mass2 L ≤ 1) : norm2 x ≤ R :=
  (sq_le_sq₀ (normOf_nonneg x) hR).1 <| (norm_sq_le_of_step_bounds (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem discretize_step_le (x : Filtration2 L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.discretize δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem SupportedIn.discretize {x : Filtration2 L} {R δ : ℝ} (h : SupportedIn x R) (hδ : 0 < δ) :
    SupportedIn (x.discretize δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((discretize_step_le x hδ a).trans (h.high a (by linarith)).le)

theorem SupportedIn.finite_range_discretize {x : Filtration2 L} {R δ : ℝ} (h : SupportedIn x R) (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  have := discretize_truncate_finite_range x 0 hδ (R + δ).toNNReal
  rwa [((h.discretize hδ).mono (Real.le_coe_toNNReal _)).truncate_eq_self] at this

theorem SupportedIn.integral_discretize_eq_sum {x : Filtration2 L} {R δ : ℝ} (h : SupportedIn x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.discretize δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have hStepEqOnGrid : ∀ i : ℤ, (x.discretize δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [step_discretize, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.discretize hδ).mono hK
  rw [integral_eq_sum_ceil_grid hδ (r := K) (fun a => by rw [hStepEqOnGrid, step_discretize, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, hStepEqOnGrid]

theorem SupportedIn.integral_step_sub_sum_bound {x : Filtration2 L} {R φ ε δ : ℝ} (h : SupportedIn x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (distBound2 : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * mass2 L + 2 * K * ε) := by
  have int := integrable_step_of_finite_range fin χ h₀ h₁
  have main := integral_sub_right_sum_bound hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => val_mono (x.anti hab)) distBound2 (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [val_le_total (x.step (-(K * δ))), val_nonneg (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem dist_translate_self (hm : mass2 L = 1) (x : Filtration2 L) (c : ℝ) : dist (x.translate2 c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, inner_translate_left,
    inner_translate_right, inner_translate_left, degree_translate, hm]
  congr 1
  ring

theorem abs_degree_sub_le_dist (hm : mass2 L = 1) (x y : Filtration2 L) : |x.mean2 - y.mean2| ≤ dist x y := by
  have h := abs_inner_sub_le_norm_mul_dist (const 1) x y
  have e : norm2 (const 1 : Filtration2 L) = 1 := by
    rw [← Real.sqrt_sq (normOf_nonneg _), ← inner_self, inner_const_left, firstMoment_const, hm]
    simp
  rwa [inner_const_left, inner_const_left, e, one_mul, one_mul, one_mul] at h

theorem dist_truncation_le2 (hm : mass2 L = 1) (x y : Filtration2 L) : dist x.center2 y.center2 ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.center2 (y.translate2 (-x.mean2)) y.center2
  have h₂ : dist x.center2 (y.translate2 (-x.mean2)) = dist x y := dist_translate_translate x y _
  have h₃ : dist (y.translate2 (-x.mean2)) y.center2 = |y.mean2 - x.mean2| := by
    rw [← dist_translate_self hm y.center2, center2, translate_translate]
    congr 2
    ring
  have h₄ := abs_degree_sub_le_dist hm y x
  rw [dist_comm] at h₄
  linarith

end Filtration2
end AuxiliaryTheory
