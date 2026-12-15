/- Reading edition
Computes the Fourier transform on the mixed space of a Gaussian weighted by real
coordinates in A, factoring it into one-dimensional real and complex integrals evaluated
explicitly.
-/

import Mathlib
import P.Analytic.M.MixedSpaceFourierTransform
import P.Analytic.O.OneDimGaussianFourier
import P.Analytic.C.ComplexPlaneGaussianFourier

namespace Deduction2.HeckeAnalysis.FourierTransform2

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def realPlaceFourierFactor (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) (x : ℝ) : ℂ :=
  (if v ∈ A then (x : ℂ) else 1) * exp (-((Real.pi * y v.1 * x ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (x * b.1 v) : ℝ) : ℂ) * I)

private noncomputable def complexPlaceFourierFactor (y : InfinitePlace K → ℝ) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) (u : ℂ) : ℂ :=
  exp (-((Real.pi * (2 * y w.1) * ‖u‖ ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (2 * (u * b.2 w).re) : ℝ) : ℂ) * I)

private lemma mixedGaussian_mul_character_eq_prod (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b z : mixedSpace K) :
    mixedGaussian K A y z * exp (-((2 * Real.pi * mixedPairing K z b : ℝ) : ℂ) * I) =
      (∏ v, realPlaceFourierFactor A y b v (z.1 v)) * ∏ w, complexPlaceFourierFactor y b w (z.2 w) := by
  simp only [realPlaceFourierFactor, complexPlaceFourierFactor, mixedGaussian, mixedPairing]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, neg_add, ← Finset.sum_neg_distrib]
  ring

private lemma integrable_realFactor (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    Integrable (realPlaceFourierFactor A y b v) := by
  by_cases h : v ∈ A
  · refine (integrable_mul_gaussian_phase (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [realPlaceFourierFactor, h, ite_true]
  · refine (integrable_gaussian_phase (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [realPlaceFourierFactor, h, ite_false, one_mul]

omit [NumberField K] in
private lemma integrable_complexFactor (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) : Integrable (complexPlaceFourierFactor y b w) :=
  integrable_complex_gaussian_phase (y w.1) (hy _) (b.2 w)

private lemma integral_realFactor (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    ∫ x, realPlaceFourierFactor A y b v x = (if v ∈ A then -I else 1) * (if v ∈ A then (((y v.1)⁻¹ : ℝ) : ℂ) else 1) *
      (if v ∈ A then ((b.1 v : ℝ) : ℂ) else 1) * ((y v.1 ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ)) := by
  by_cases h : v ∈ A
  · simp only [realPlaceFourierFactor, h, ite_true]
    rw [integral_mul_gaussian_phase (y v.1) (hy _) (b.1 v)]
    have h32 : y v.1 ^ (-(3 : ℝ) / 2) = y v.1 ^ (-(1 : ℝ) / 2) * (y v.1)⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) / 2 + (-1) by norm_num, Real.rpow_add (hy _),
        Real.rpow_neg_one]
    rw [h32]
    push_cast
    ring
  · simp only [realPlaceFourierFactor, h, ite_false, one_mul]
    rw [integral_gaussian_phase (y v.1) (hy _) (b.1 v)]

omit [NumberField K] in
private lemma integral_complexFactor (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    ∫ u, complexPlaceFourierFactor y b w u = (((2 * y w.1)⁻¹ : ℝ) : ℂ) *
      exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) :=
  integral_complex_gaussian_phase (y w.1) (hy _) (b.2 w)

theorem integrable_gaussian_mul_character (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    Integrable fun z ↦ mixedGaussian K A y z * exp (-((2 * Real.pi * mixedPairing K z b : ℝ) : ℂ) * I) := by
  have h1 : Integrable (fun x : ({w : InfinitePlace K // w.IsReal} → ℝ) ↦ ∏ v, realPlaceFourierFactor A y b v (x v)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun v ↦ integrable_realFactor A y hy b v)
  have h2 : Integrable (fun u : ({w : InfinitePlace K // w.IsComplex} → ℂ) ↦ ∏ w, complexPlaceFourierFactor y b w (u w)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun w ↦ integrable_complexFactor y hy b w)
  have h3 := h1.mul_prod h2
  simp_rw [mixedGaussian_mul_character_eq_prod]
  exact h3

theorem fourier_weighted_gaussian_eq (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    mixedFourierTransform K (mixedGaussian K A y) b =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        mixedGaussian K A (fun v ↦ (y v)⁻¹) b := by
  have hRealPlaceProd : (∏ v : {v : InfinitePlace K // v.IsReal},
        exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ))) *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) =
      exp (-((Real.pi * (∑ v, (y v.1)⁻¹ * b.1 v ^ 2 + ∑ w, 2 * (y w.1)⁻¹ * ‖b.2 w‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    push_cast
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc : ∀ t : ℝ, t ^ (-(2 : ℝ) / 2) = t⁻¹ := fun t ↦ by
    rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hL : mixedFourierTransform K (mixedGaussian K A y) b =
      (∏ v, ∫ x, realPlaceFourierFactor A y b v x) * ∏ w, ∫ u, complexPlaceFourierFactor y b w u := by
    unfold mixedFourierTransform
    simp_rw [mixedGaussian_mul_character_eq_prod]
    have := integral_prod_mul (μ := (volume : Measure ({w : InfinitePlace K // w.IsReal} → ℝ)))
      (ν := (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)))
      (fun x ↦ ∏ v, realPlaceFourierFactor A y b v (x v)) (fun u ↦ ∏ w, complexPlaceFourierFactor y b w (u w))
    rw [integral_fintype_prod_volume_eq_prod (fun v ↦ realPlaceFourierFactor A y b v),
      integral_fintype_prod_volume_eq_prod (fun w ↦ complexPlaceFourierFactor y b w)] at this
    exact this
  rw [hL]
  simp only [integral_realFactor A y hy b, integral_complexFactor y hy b, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    Finset.prod_const]
  simp only [mixedGaussian]
  rw [← hRealPlaceProd, prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, Nat.cast_ofNat, hc, mul_inv]
  push_cast
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, nrComplexPlaces]
  ring

end Deduction2.HeckeAnalysis.FourierTransform2
