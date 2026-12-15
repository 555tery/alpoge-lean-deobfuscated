/- Reading edition
Derives lower bounds for the norm and sum of squared coordinate norms of a Gaussian
witness on the closed unit disk.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.GaussianWitnessNormBounds

variable {N n : ℕ}

theorem one_le_dim_mul_bound_mul_norm_of_witness {C : Cone N n} {T : ℝ} {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N}
    {L : ℂ → Fin (n + 1) → ComplexVec N} (h : C.IsBoundedDualFrame T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 ≤ N * T * ‖X z‖ := by
  have hDual := (h.1 z hz).2 0 0
  simp only [Fin.cons_zero, ite_true] at hDual
  have hLBound : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans (h.2.2.2.2.1 z hz)
  have key : (1 : ℝ) ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
    calc (1 : ℝ) = ‖∑ i, L z 0 i * X z i‖ := by
          rw [show (∑ i, L z 0 i * X z i) = L z 0 ⬝ᵥ X z from rfl, hDual]; simp
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ = ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by simp
  calc (1 : ℝ) ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := key
    _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul ((norm_le_pi_norm _ i).trans hLBound) (norm_le_pi_norm _ i) (norm_nonneg _)
          ((norm_nonneg _).trans hLBound)
    _ = N * T * ‖X z‖ := by simp [Finset.sum_const]; ring

theorem one_le_sq_mul_coord_norm_sq_sum {C : Cone N n} {T : ℝ} {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N}
    {L : ℂ → Fin (n + 1) → ComplexVec N} (h : C.IsBoundedDualFrame T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 ≤ (N * T) ^ 2 * normSq2 (X z) := by
  have h1 := one_le_dim_mul_bound_mul_norm_of_witness h hz
  have hn : 0 ≤ normSq2 (X z) := Finset.sum_nonneg fun i _ => by positivity
  have h2 : ‖X z‖ ≤ Real.sqrt (normSq2 (X z)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) hn]
    exact Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have h3 : ‖X z‖ ^ 2 ≤ normSq2 (X z) := by
    calc ‖X z‖ ^ 2 ≤ Real.sqrt (normSq2 (X z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = normSq2 (X z) := Real.sq_sqrt hn
  calc (1 : ℝ) ≤ (N * T * ‖X z‖) ^ 2 := by nlinarith
    _ = (N * T) ^ 2 * ‖X z‖ ^ 2 := by ring
    _ ≤ (N * T) ^ 2 * normSq2 (X z) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

end ArithmeticCore.Hyperbolic2.GaussianWitnessNormBounds
