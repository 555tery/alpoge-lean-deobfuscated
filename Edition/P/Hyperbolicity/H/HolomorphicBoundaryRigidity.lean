/- Reading edition
Proves that holomorphic scalar functions with real boundary values and holomorphic matrix
functions with Hermitian boundary values are constant on the closed unit disk.
-/

import Mathlib

open Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.AnalyticSetup.PositiveMatrixSpectralFactorization.HolomorphicBoundaryRigidity

private lemma im_eq_zero_on_closed_ball_of_sphere {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hImZero2 : ∀ z ∈ sphere (0 : ℂ) 1, (f z).im = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, (f z).im = 0 := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hBounded3 : Bornology.IsBounded (ball (0 : ℂ) 1) := isBounded_ball
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hClosureBall : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  intro z hz
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → Real.exp (-(s * (f z).im)) ≤ 1 := by
    intro s hs
    have hd : DiffContOnCl ℂ (fun w => exp ((s : ℂ) * I * f w)) (ball 0 1) :=
      ((differentiable_exp.comp_differentiableOn
        ((differentiableOn_const _).mul hf))).diffContOnCl_ball hsub
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le hBounded3 hd (C := 1)
      (fun w hw => by
        rw [hfr] at hw
        rw [Complex.norm_exp]
        have : ((s : ℂ) * I * f w).re = -(s * (f w).im) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [this, hImZero2 w hw, mul_zero, neg_zero, Real.exp_zero]) (hClosureBall ▸ hz)
    rw [Complex.norm_exp] at h
    have : ((s : ℂ) * I * f z).re = -(s * (f z).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rwa [this] at h
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  rw [Real.exp_le_one_iff] at h1 h2
  linarith

theorem eq_center_of_real_boundary {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hImZero2 : ∀ z ∈ sphere (0 : ℂ) 1, (f z).im = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, f z = f 0 := by
  have hRBound : (0 : ℝ) < R := zero_lt_one.trans hR
  have han : AnalyticOnNhd ℂ f (ball 0 R) := hf.analyticOnNhd isOpen_ball
  have hNormProd := im_eq_zero_on_closed_ball_of_sphere hR hf hImZero2
  have hRealization : ∀ᶠ z in 𝓝 (0 : ℂ), f z = f 0 := by
    rcases (han 0 (mem_ball_self hRBound)).eventually_constant_or_nhds_le_map_nhds with h | h
    · exact h
    · exfalso
      have hS : {w : ℂ | w.im = 0} ∈ Filter.map f (𝓝 (0 : ℂ)) := by
        rw [Filter.mem_map]
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
        exact hNormProd w (ball_subset_closedBall hw)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (h hS)
      have hmem : f 0 + ((ε / 2 : ℝ) : ℂ) * I ∈ ball (f 0) ε := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      have hTauImPos := hball hmem
      simp only [Set.mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero,
        add_zero, mul_one] at hTauImPos
      rw [hNormProd 0 (mem_closedBall_self zero_le_one)] at hTauImPos
      linarith [half_pos hε]
  have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hRBound) hRealization
  exact fun z hz => heq (closedBall_subset_ball hR hz)

theorem eq_center_of_hermitian_boundary {k : ℕ} {P : ℂ → Fin k → Fin k → ℂ} {R : ℝ} (hR : 1 < R)
    (hP : DifferentiableOn ℂ P (ball 0 R))
    (hh : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (P z)).IsHermitian) :
    ∀ z ∈ closedBall (0 : ℂ) 1, P z = P 0 := by
  have hd : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) (ball 0 R) := fun i j =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hP i) j
  have hconj : ∀ z ∈ sphere (0 : ℂ) 1, ∀ i j, P z i j = starRingEnd ℂ (P z j i) := by
    intro z hz i j
    have := (hh z hz).apply i j
    simpa using this.symm
  intro z hz
  funext i j
  have hs := eq_center_of_real_boundary hR ((hd i j).add (hd j i)) (by
    intro w hw
    show (P w i j + P w j i).im = 0
    rw [add_im, hconj w hw i j, conj_im]
    ring) z hz
  have ht := eq_center_of_real_boundary hR
    ((differentiableOn_const I).mul ((hd i j).sub (hd j i))) (by
    intro w hw
    show (I * (P w i j - P w j i)).im = 0
    rw [hconj w hw i j]
    simp only [mul_im, I_re, I_im, sub_re, sub_im, conj_re, conj_im]
    ring) z hz
  change P z i j + P z j i = P 0 i j + P 0 j i at hs
  change I * (P z i j - P z j i) = I * (P 0 i j - P 0 j i) at ht
  have ht' : P z i j - P z j i = P 0 i j - P 0 j i :=
    mul_left_cancel₀ I_ne_zero ht
  linear_combination (hs + ht') / 2

end ArithmeticCore.Hyperbolic2.AnalyticSetup.PositiveMatrixSpectralFactorization.HolomorphicBoundaryRigidity
