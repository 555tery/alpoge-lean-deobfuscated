/- Reading edition
Computes the one-dimensional Fourier transform of the Gaussian exp(−πyx²) and of x times
it, proving integrability and evaluating both integrals through completing the square and
differentiation.
-/

import Mathlib

namespace Deduction2.HeckeAnalysis.FourierTransform2

open Complex MeasureTheory Filter Topology

private lemma gaussian_mul_phase_eq_exp_quadratic (y b x : ℝ) :
    Complex.exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * Complex.exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma pi_mul_re_pos (y : ℝ) (hy : 0 < y) : 0 < (((Real.pi * y : ℝ) : ℂ)).re := by
  rw [Complex.ofReal_re]
  positivity

theorem integrable_gaussian_phase (y : ℝ) (hy : 0 < y) (b : ℝ) :
    Integrable fun x : ℝ ↦
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have h : (fun x : ℝ ↦
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I)) =
      fun x : ℝ ↦ Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        (-2 * Real.pi * b * I) * x + 0) := funext (gaussian_mul_phase_eq_exp_quadratic y b)
  rw [h]
  exact integrable_cexp_quadratic (pi_mul_re_pos y hy) _ _

theorem integral_gaussian_phase (y : ℝ) (hy : 0 < y) (b : ℝ) :
    ∫ x : ℝ, exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      ((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  simp_rw [gaussian_mul_phase_eq_exp_quadratic y b]
  have hNegPiYReNeg : (-((Real.pi * y : ℝ) : ℂ)).re < 0 := by
    rw [Complex.neg_re]; exact neg_neg_of_pos (pi_mul_re_pos y hy)
  rw [integral_cexp_quadratic hNegPiYReNeg]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  · have h1 : (Real.pi : ℂ) / - -((Real.pi * y : ℝ) : ℂ) = ((y⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow (inv_nonneg.2 hy.le)]
    congr 1
    rw [Real.inv_rpow hy.le, neg_div, Real.rpow_neg hy.le]
  · push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring_nf

private lemma norm_exp_quadratic_eq2 (y b x : ℝ) :
    ‖Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)‖ =
      Real.exp (-(Real.pi * y) * x ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two]

private lemma tendsto_exp_quadratic_zero (y : ℝ) (hy : 0 < y) (b : ℝ) (l : Filter ℝ)
    (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (fun x : ℝ ↦
      Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_exp_quadratic_eq2]
  have hneg : -(Real.pi * y) < 0 := by
    have : 0 < Real.pi * y := by positivity
    linarith
  exact Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg hneg)

private lemma hasDerivAt_exp_quadratic (a c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ) ^ 2 + c * t + 0))
      ((-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) x := by
  have h : HasDerivAt (fun z : ℂ ↦ Complex.exp (-a * z ^ 2 + c * z + 0))
      ((-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) (x : ℂ) := by
    have := ((((hasDerivAt_pow 2 (x : ℂ)).const_mul (-a)).add
      ((hasDerivAt_id (x : ℂ)).const_mul c)).add_const 0).cexp
    refine HasDerivAt.congr_deriv (f := fun z : ℂ ↦ Complex.exp (-a * z ^ 2 + c * z + 0)) this ?_
    simp only [id, Pi.add_apply]
    push_cast
    ring_nf
  exact h.comp_ofReal

theorem integrable_mul_gaussian_phase (y : ℝ) (hy : 0 < y) (b : ℝ) :
    Integrable fun x : ℝ ↦ (x : ℂ) *
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have hg := (integrable_mul_cexp_neg_mul_sq (pi_mul_re_pos y hy)).norm
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  have h1 : exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) = Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
    congr 1
    push_cast
    ring
  have h2 : exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) = Complex.exp (((-(2 * Real.pi * (x * b)) : ℝ) : ℂ) * I) := by
    push_cast
    ring_nf
  rw [mul_assoc, norm_mul, norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul]

theorem integral_mul_gaussian_phase (y : ℝ) (hy : 0 < y) (b : ℝ) :
    ∫ x : ℝ, (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      -I * ((y ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  have hGaussianIntegrand : ∀ x : ℝ, (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) = (x : ℂ) *
      Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0) := by
    intro x
    rw [mul_assoc, gaussian_mul_phase_eq_exp_quadratic]
  have hI := integrable_mul_gaussian_phase y hy b
  have hGaussianAux := integrable_gaussian_phase y hy b
  have hGaussianMoment := integral_gaussian_phase y hy b
  simp_rw [gaussian_mul_phase_eq_exp_quadratic y b] at hGaussianAux hGaussianMoment
  simp_rw [hGaussianIntegrand] at hI ⊢
  set a : ℂ := ((Real.pi * y : ℝ) : ℂ) with ha
  set c : ℂ := -2 * Real.pi * b * I with hc
  have hd := integral_of_hasDerivAt_of_tendsto (hasDerivAt_exp_quadratic a c)
    (by
      have : (fun x : ℝ ↦ (-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) =
          fun x : ℝ ↦ (-2 * a) * ((x : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) +
            c * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0) := by
        funext x; ring
      rw [this]
      exact (hI.const_mul _).add (hGaussianAux.const_mul _))
    (tendsto_exp_quadratic_zero y hy b atBot
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun x ↦ by simp))
    (tendsto_exp_quadratic_zero y hy b atTop (tendsto_pow_atTop two_ne_zero))
  have key : ∫ x : ℝ, (-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0) =
      (-2 * a) * (∫ x : ℝ, (x : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) +
        c * (∫ x : ℝ, Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI.const_mul _) (hGaussianAux.const_mul _)]
    congr 1
    funext x
    ring
  rw [key, hGaussianMoment, sub_zero] at hd
  have ha0 : a ≠ 0 := by
    rw [ha]; exact_mod_cast (by positivity : (0 : ℝ) < Real.pi * y).ne'
  have hGaussianIntegral : ∫ x : ℝ, (x : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0) =
      c / (2 * a) * (((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ))) := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero ha0)]
    linear_combination (-1 : ℂ) * hd
  rw [hGaussianIntegral]
  have h3 : y ^ (-(3 : ℝ) / 2) = y ^ (-(1 : ℝ) / 2) * y⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy]
    norm_num
  rw [h3, ha, hc]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

end Deduction2.HeckeAnalysis.FourierTransform2
