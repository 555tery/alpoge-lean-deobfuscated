/- Reading edition
Establishes continuity, scaling and comparison bounds for the sum of squared coordinate
norms and expands the squared norm of a vector minus a scalar multiple.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

namespace ArithmeticCore.Hyperbolic2.SquaredNormEstimates

open ArithmeticCore.Hyperbolic2

variable {N : ℕ}

theorem sum_norm_sq_nonneg21 (v : ComplexVec N) : 0 ≤ normSq2 v := by
  unfold normSq2; positivity

theorem sum_norm_sq_smul5 (c : ℂ) (y : ComplexVec N) : normSq2 (c • y) = ‖c‖ ^ 2 * normSq2 y := by
  unfold normSq2; rw [Finset.mul_sum]; congr 1; ext i; simp [mul_pow]

theorem sum_norm_sq_sub_le (a b : ComplexVec N) : normSq2 (a - b) ≤ 2 * normSq2 a + 2 * normSq2 b := by
  unfold normSq2; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a i) (b i)) 2
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

theorem norm_star_dot_le_sq_norm_add (a b : ComplexVec N) : ‖star a ⬝ᵥ b‖ ≤ normSq2 a + normSq2 b := by
  unfold normSq2 dotProduct
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖), norm_nonneg (a i), norm_nonneg (b i)]

theorem sq_norm_le_dim_mul_bound_sq {M : ℝ} {v : ComplexVec N} (h : ‖v‖ ≤ M) : normSq2 v ≤ N * M ^ 2 := by
  unfold normSq2
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans h) 2
    _ = N * M ^ 2 := by simp

theorem sq_norm_sub_smul_eq (a b : ComplexVec N) (c : ℂ) :
    normSq2 (a - c • b) = normSq2 a + ‖c‖ ^ 2 * normSq2 b - 2 * (c * star (star b ⬝ᵥ a)).re := by
  unfold normSq2 dotProduct
  rw [star_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, star_mul']
  ring

theorem norm_sq_le_sum_norm_sq8 (v : ComplexVec N) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have h0 : 0 ≤ normSq2 v := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := by gcongr
    _ = normSq2 v := Real.sq_sqrt h0

theorem continuous_sum_norm_sq5 : Continuous (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem sum_norm_sq_ne_zero {v : ComplexVec N} (hWitness : v ≠ 0) : normSq2 v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hWitness
  have h1 : 0 < ‖v i‖ ^ 2 := by positivity
  have h2 : ‖v i‖ ^ 2 ≤ normSq2 v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  linarith

end ArithmeticCore.Hyperbolic2.SquaredNormEstimates
