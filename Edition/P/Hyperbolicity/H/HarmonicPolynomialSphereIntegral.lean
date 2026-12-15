/- Reading edition
Uses Gaussian integration by parts and homogeneity to prove that every homogeneous
harmonic polynomial of positive degree integrates to zero over the unit sphere.
-/

import P.Hyperbolicity.P.PolynomialEvalDerivatives
import P.Hyperbolicity.P.PolarCoordinateIntegral

open MeasureTheory Metric Set MvPolynomial Real
open ArithmeticCore.Hyperbolic2.viscosityMeanValueInequality.PolynomialEvalDerivatives ArithmeticCore.Hyperbolic2.viscosityMeanValueInequality.PolarCoordinateIntegral
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.viscosityMeanValueInequality.HarmonicPolynomialIntegrals

variable {d : ℕ}

private lemma exists_polynomial_growth_bound (q : MvPolynomial (Fin d) ℝ) :
    ∃ C N, ∀ x : EuclideanSpace ℝ (Fin d), |eval (fun i => x i) q| ≤ C * (1 + ‖x‖) ^ N := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨C₁, N₁, h₁⟩ := hp
    obtain ⟨C₂, N₂, h₂⟩ := hq
    refine ⟨|C₁| + |C₂|, N₁ + N₂, fun x => ?_⟩
    have h1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have e₁ : (1 + ‖x‖) ^ N₁ ≤ (1 + ‖x‖) ^ (N₁ + N₂) := pow_le_pow_right₀ h1 (by omega)
    have e₂ : (1 + ‖x‖) ^ N₂ ≤ (1 + ‖x‖) ^ (N₁ + N₂) := pow_le_pow_right₀ h1 (by omega)
    have p0 : 0 ≤ (1 + ‖x‖) ^ N₁ := by positivity
    have q0 : 0 ≤ (1 + ‖x‖) ^ N₂ := by positivity
    rw [map_add]
    calc |eval (fun i => x i) p + eval (fun i => x i) q|
        ≤ |eval (fun i => x i) p| + |eval (fun i => x i) q| := abs_add_le _ _
      _ ≤ C₁ * (1 + ‖x‖) ^ N₁ + C₂ * (1 + ‖x‖) ^ N₂ := add_le_add (h₁ x) (h₂ x)
      _ ≤ |C₁| * (1 + ‖x‖) ^ (N₁ + N₂) + |C₂| * (1 + ‖x‖) ^ (N₁ + N₂) :=
        add_le_add (mul_le_mul (le_abs_self _) e₁ p0 (abs_nonneg _))
          (mul_le_mul (le_abs_self _) e₂ q0 (abs_nonneg _))
      _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨C, N, h⟩ := hp
    refine ⟨C, N + 1, fun x => ?_⟩
    have hi : |x i| ≤ 1 + ‖x‖ := by
      have := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at this; linarith [norm_nonneg x]
    rw [map_mul, eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h x) hi (abs_nonneg _) ((abs_nonneg _).trans (h x))

private lemma integrable_on_pow_mul_gaussian (n : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ n * exp (-y ^ 2)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_sq one_pos (s := n)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).congr_fun (fun y _ => by simp) measurableSet_Ioi

private lemma integrable_norm_pow_mul_gaussian (hd : 0 < d) (N : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => (1 + ‖x‖) ^ N * exp (-‖x‖ ^ 2)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  refine (integrable_fun_norm_addHaar volume (f := fun y => (1 + y) ^ N * exp (-y ^ 2))).2 ?_
  rw [finrank_euclideanSpace_fin]
  have : (fun y : ℝ => y ^ (d - 1) • ((1 + y) ^ N * exp (-y ^ 2))) = fun y =>
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (y ^ (d - 1 + j) * exp (-y ^ 2)) := by
    funext y
    rw [smul_eq_mul, add_comm (1 : ℝ) y, add_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, pow_add]; ring
  rw [this]
  exact integrable_finsetSum _ fun j _ => (integrable_on_pow_mul_gaussian _).const_mul _

private lemma integrable_eval_mul_gaussian (hd : 0 < d) (q : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) q * exp (-‖x‖ ^ 2)) := by
  obtain ⟨C, N, hC⟩ := exists_polynomial_growth_bound q
  refine ((integrable_norm_pow_mul_gaussian hd N).const_mul C).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((contDiff_eval2 q).continuous.mul
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC x) (exp_pos _).le

private lemma has_fderiv_at_gaussian (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => exp (-‖x‖ ^ 2))
      (exp (-‖x‖ ^ 2) • -((2 : ℕ) • (innerSL ℝ x : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg).exp

private lemma fderiv_gaussian_single (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => exp (-‖x‖ ^ 2)) x (EuclideanSpace.single i 1) =
      -2 * (x i * exp (-‖x‖ ^ 2)) := by
  rw [(has_fderiv_at_gaussian x).fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

private lemma fderiv_eval_single_eq_eval_pderiv (q : MvPolynomial (Fin d) ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => eval (fun j => x j) q) x (EuclideanSpace.single i 1) =
      eval (fun j => x j) (pderiv i q) := by
  rw [fderiv_mvPolynomial_eval_apply]
  simp

private lemma gaussian_integral_pderiv (hd : 0 < d) (q : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), eval (fun j => x j) (pderiv i q) * exp (-‖x‖ ^ 2) =
      2 * ∫ x : EuclideanSpace ℝ (Fin d), eval (fun j => x j) (X i * q) * exp (-‖x‖ ^ 2) := by
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x : EuclideanSpace ℝ (Fin d) => eval (fun j => x j) q) (g := fun x : EuclideanSpace ℝ (Fin d) => exp (-‖x‖ ^ 2))
    (v := EuclideanSpace.single i 1) ?_ ?_ (integrable_eval_mul_gaussian hd q)
    (fun x _ => (contDiff_eval2 q).differentiable (by simp) x)
    (fun x _ => (has_fderiv_at_gaussian x).differentiableAt)
  · simp only [fderiv_eval_single_eq_eval_pderiv, fderiv_gaussian_single] at key
    have : ∫ x : EuclideanSpace ℝ (Fin d), eval (fun j => x j) (X i * q) * exp (-‖x‖ ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin d), (-1 / 2) * (eval (fun j => x j) q * (-2 * (x i * exp (-‖x‖ ^ 2)))) := by
      congr 1; funext x; simp only [map_mul, eval_X]; ring
    rw [this, integral_const_mul, key]; ring
  · simpa only [fderiv_eval_single_eq_eval_pderiv] using integrable_eval_mul_gaussian hd (pderiv i q)
  · simp only [fderiv_gaussian_single]
    refine ((integrable_eval_mul_gaussian hd (X i * q)).const_mul (-2)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, eval_X]; ring

private lemma eval_smul_of_isHomogeneous {p : MvPolynomial (Fin d) ℝ} {k : ℕ} (hp : p.IsHomogeneous k)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : eval (fun i => (t • x) i) p = t ^ k * eval (fun i => x i) p := by
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.prod_congr rfl (fun i _ => mul_pow t (x i) (m i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have h := hp (mem_support_iff.mp hm)
  have : ∑ i ∈ m.support, m i = k := by simpa [Finsupp.weight_apply, Finsupp.sum] using h
  rw [this]; ring

private lemma gaussian_integral_harmonic_eq_zero (hd : 0 < d) (p : MvPolynomial (Fin d) ℝ) {k : ℕ}
    (hk : 0 < k) (hp : p.IsHomogeneous k) (hh : ∑ j, pderiv j (pderiv j p) = 0) :
    ∫ x : EuclideanSpace ℝ (Fin d), eval (fun j => x j) p * exp (-‖x‖ ^ 2) = 0 := by
  have hsum : ∀ f : Fin d → MvPolynomial (Fin d) ℝ,
      ∫ x : EuclideanSpace ℝ (Fin d), eval (fun j => x j) (∑ i, f i) * exp (-‖x‖ ^ 2) =
        ∑ i, ∫ x : EuclideanSpace ℝ (Fin d), eval (fun j => x j) (f i) * exp (-‖x‖ ^ 2) := by
    intro f
    simp only [map_sum, Finset.sum_mul]
    exact integral_finsetSum _ fun i _ => integrable_eval_mul_gaussian hd _
  have h1 := hsum fun j => pderiv j (pderiv j p)
  rw [hh] at h1
  simp only [map_zero, zero_mul, integral_zero] at h1
  simp only [gaussian_integral_pderiv hd] at h1
  rw [← Finset.mul_sum, ← hsum, hp.sum_X_mul_pderiv] at h1
  have h2 : ∫ x : EuclideanSpace ℝ (Fin d), eval (fun j => x j) (k • p) * exp (-‖x‖ ^ 2) =
      k * ∫ x : EuclideanSpace ℝ (Fin d), eval (fun j => x j) p * exp (-‖x‖ ^ 2) := by
    rw [← integral_const_mul]; congr 1; funext x; rw [map_nsmul, nsmul_eq_mul]; ring
  rw [h2] at h1
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rcases mul_eq_zero.1 h1.symm with h | h
  · norm_num at h
  · exact (mul_eq_zero.1 h).resolve_left hk'.ne'

theorem sphere_integral_harmonic_eq_zero (hd : 0 < d) (p : MvPolynomial (Fin d) ℝ) {k : ℕ} (hk : 0 < k)
    (hp : p.IsHomogeneous k) (hh : ∑ j, pderiv j (pderiv j p) = 0) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => x.1 i) p ∂volume.toSphere = 0 := by
  have hG := gaussian_integral_harmonic_eq_zero hd p hk hp hh
  rw [integral_eq_polar hd _ (integrable_eval_mul_gaussian hd p)] at hG
  have hinner : ∀ t ∈ Ioi (0 : ℝ), t ^ (d - 1) * ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      eval (fun j => (t • x.1) j) p * exp (-‖t • x.1‖ ^ 2) ∂volume.toSphere =
      (∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => x.1 i) p ∂volume.toSphere) *
        (t ^ (d - 1 + k) * exp (-t ^ 2)) := by
    intro t ht
    have : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun j => (t • x.1) j) p * exp (-‖t • x.1‖ ^ 2) =
        (t ^ k * exp (-t ^ 2)) * eval (fun i => x.1 i) p := by
      intro x
      rw [eval_smul_of_isHomogeneous hp, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        norm_eq_of_mem_sphere x, mul_one]
      ring
    simp_rw [this]
    rw [integral_const_mul, pow_add]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul] at hG
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (d - 1 + k) * exp (-t ^ 2) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integrable_on_pow_mul_gaussian (d - 1 + k))]
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi 0)
        fun t (ht : 0 < t) => ⟨(mul_pos (pow_pos ht _) (exp_pos _)).ne', ht⟩)
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact (mul_pos (pow_pos ht _) (exp_pos _)).le
  exact (mul_eq_zero.1 hG).resolve_right hpos.ne'

end ArithmeticCore.Hyperbolic2.viscosityMeanValueInequality.HarmonicPolynomialIntegrals
