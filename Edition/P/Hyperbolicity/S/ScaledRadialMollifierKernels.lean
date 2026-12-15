/- Reading edition
Defines scaled radial mollifier kernels and their averaging operator, then proves
positivity, symmetry, support bounds, normalization and commutation of kernel convolution.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.RadialMollifierKernels

variable {n : ℕ}

def scaledKernel (ρ : ComplexVec n → ℝ) (s : ℝ) (y x : ComplexVec n) : ℝ := (s ^ (2 * n))⁻¹ * ρ (s⁻¹ • (x - y))

def mollify4 (ρ : ComplexVec n → ℝ) (s : ℝ) (f : ComplexVec n → ℂ) (y : ComplexVec n) : ℂ :=
  ∫ x, scaledKernel ρ s y x • f x

theorem scaled_kernel_nonneg {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) (s : ℝ) (y x : ComplexVec n) :
    0 ≤ scaledKernel ρ s y x :=
  mul_nonneg (inv_nonneg.2 ((even_two_mul n).pow_nonneg s)) (hρ.2.1 _)

theorem scaled_kernel_eq_zero_of_le_dist {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) {s : ℝ} (hs : 0 < s) {y x : ComplexVec n}
    (h : s ≤ dist x y) : scaledKernel ρ s y x = 0 := by
  by_contra hNonzero
  have h0 : ρ (s⁻¹ • (x - y)) ≠ 0 := fun h0 => hNonzero (by simp [scaledKernel, h0])
  have hm := hρ.2.2.1 (subset_tsupport _ h0)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs] at hm
  rw [dist_eq_norm] at h
  have := (inv_mul_lt_iff₀ hs).1 hm
  linarith

theorem scaled_kernel_symm {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) (s : ℝ) (y x : ComplexVec n) :
    scaledKernel ρ s y x = scaledKernel ρ s x y := by
  have h := hρ.2.2.2.2 (-1) (s⁻¹ • (x - y)) (by simp)
  rw [neg_one_smul, ← smul_neg, neg_sub] at h
  simp [scaledKernel, h]

theorem continuous_scaled_kernel {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) (s : ℝ) :
    Continuous fun p : ComplexVec n × ComplexVec n => scaledKernel ρ s p.1 p.2 :=
  continuous_const.mul (hρ.1.continuous.comp
    ((continuous_snd.sub continuous_fst).const_smul s⁻¹))

theorem scaled_kernel_bounded_above {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) (s : ℝ) :
    ∃ C, ∀ y x, scaledKernel ρ s y x ≤ C := by
  have hcs : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hρ.1.continuous.bddAbove_range_of_hasCompactSupport hcs
  refine ⟨(s ^ (2 * n))⁻¹ * C, fun y x => ?_⟩
  exact mul_le_mul_of_nonneg_left (hC ⟨_, rfl⟩) (inv_nonneg.2 ((even_two_mul n).pow_nonneg s))

theorem integral_scaled_kernel_change_vars {ρ : ComplexVec n → ℝ} {s : ℝ} (hs : 0 < s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ComplexVec n → E) (y : ComplexVec n) :
    ∫ x, scaledKernel ρ s y x • f x = ∫ ζ, ρ ζ • f (y + s • ζ) := by
  set G : ComplexVec n → E := fun w => scaledKernel ρ s y (y + w) • f (y + w) with hG
  have hfin : Module.finrank ℝ (ComplexVec n) = 2 * n := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]; simp [mul_comm]
  have hsPow : 0 < s ^ (2 * n) := pow_pos hs _
  have key : ∀ ζ : ComplexVec n, ρ ζ • f (y + s • ζ) = (s ^ (2 * n)) • G (s • ζ) := by
    intro ζ
    simp only [hG, scaledKernel, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [← mul_assoc, mul_inv_cancel₀ hsPow.ne', one_mul]
  have h1 : ∫ x, scaledKernel ρ s y x • f x = ∫ w, G w := (integral_add_left_eq_self _ y).symm
  rw [h1, integral_congr_ae (Eventually.of_forall key), integral_smul,
    Measure.integral_comp_smul, hfin, smul_smul, abs_of_pos (inv_pos.2 hsPow), mul_inv_cancel₀ hsPow.ne',
    one_smul]

theorem integral_scaled_kernel_eq_one {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) {s : ℝ} (hs : 0 < s) (y : ComplexVec n) :
    ∫ x, scaledKernel ρ s y x = 1 := by
  have := integral_scaled_kernel_change_vars (ρ := ρ) hs (fun _ => (1 : ℝ)) y
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hρ.2.2.2.1]

theorem scaled_kernel_convolution_comm {ρ : ComplexVec n → ℝ} (s t : ℝ) (y x : ComplexVec n) :
    ∫ z, scaledKernel ρ t y z * scaledKernel ρ s z x = ∫ z, scaledKernel ρ s y z * scaledKernel ρ t z x := by
  rw [← integral_sub_left_eq_self _ volume (y + x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e1 : y + x - z - y = x - z := by abel
  have e2 : x - (y + x - z) = z - y := by abel
  simp only [scaledKernel, e1, e2]
  ring

end ArithmeticCore.Hyperbolic2.RadialMollifierKernels
