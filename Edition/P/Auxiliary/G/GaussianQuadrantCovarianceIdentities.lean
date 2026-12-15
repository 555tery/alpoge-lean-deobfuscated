/- Reading edition
Shows that Gaussian quadrant probabilities depend only on the covariance entries, computes
second moments of the bivariate Gaussian measure, and recovers filtration norms and Gram
pairings from Gaussian quadrant values.
-/

module

public import P.Auxiliary.G.GaussianPairQuadrantMeasures
public import P.Auxiliary.F.FiltrationMomentsAndIndicators

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AuxiliaryTheory
open MetricCone

theorem gaussianQuadrant_congr_cov {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : gaussianQuadrant p q r a b = gaussianQuadrant p' q' r' a b := by
  have law : gaussianPair p q r = gaussianPair p' q' r' := by
    refine measure_eq_of_bivariate_mgf_eq_pos (gaussian_pair_has_all_exp_moments _ _ _)
        (gaussian_pair_has_all_exp_moments _ _ _) fun s _ t _ => ?_
    rw [bivariate_mgf_gaussian_pair, bivariate_mgf_gaussian_pair]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← gaussianPair_quadrant, law, gaussianPair_quadrant]

theorem integral_fst_sq_bivariateGaussian (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂gaussianPair p q r = p ^ 2 := by
  have h := integral_sq_sub_gaussianPair p 0 0
  rw [integral_gaussianPair _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem integral_snd_sq_bivariateGaussian (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂gaussianPair p q r = q ^ 2 + r ^ 2 := by
  have h := integral_sq_sub_gaussianPair 0 q r
  rw [integral_gaussianPair _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem Filtration2.norm_gram_of_gaussianQuadrant {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianQuadrant p q r a b) :
    norm2 x ^ 2 = p ^ 2 ∧ pairing2 x y = p * q ∧ norm2 y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : Filtration2.jointMeasure x y = gaussianPair p q r :=
    Filtration2.jointMeasure_unique _ _ fun a b => (gaussianPair_quadrant p q r a b).trans (h a b).symm
  have fst : norm2 x ^ 2 = p ^ 2 := by
    rw [Filtration2.norm_sq_eq_integral_sq, ← Filtration2.map_fst_jointMeasure x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_fst_sq_bivariateGaussian]
  have snd : norm2 y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [Filtration2.norm_sq_eq_integral_sq, ← Filtration2.map_snd_jointMeasure x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_snd_sq_bivariateGaussian]
  refine ⟨fst, ?_, snd⟩
  rw [pairing2, fst, snd, Filtration2.dist_sq_eq_integral_shiftOverlap, law, integral_sq_sub_gaussianPair]
  ring

end AuxiliaryTheory
