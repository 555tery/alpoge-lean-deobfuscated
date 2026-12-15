/- Reading edition
Shows a nonvanishing analytic map on the closed unit disk with unit squared norm on the
boundary circle has squared norm at most one throughout the disk, under stated background
hypotheses.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.U.UnitDiscLeviMaximumPrinciple

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.AnalyticDiskNormBound

theorem sq_norm_le_one_of_boundary (hL : leviFormCalculus) (hG : diskGreenFormulas) (hGram17 : GramExistenceAndDeterminantChange) {N : ℕ} {X : ℂ → ComplexVec N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1) : ∀ z ∈ closedBall (0 : ℂ) 1, normSq2 (X z) ≤ 1 := by
  have hpos : ∀ y : ComplexVec N, y ≠ 0 → 0 < normSq2 y := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hlog : ∀ y : ComplexVec N, y ≠ 0 → ContDiffAt ℝ 2 (fun w : ComplexVec N => Real.log (normSq2 w)) y := by
    intro y hy
    have hn : ContDiff ℝ 2 (normSq2 : ComplexVec N → ℝ) := by
      unfold normSq2
      exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact (Real.contDiffAt_log.mpr (hpos y hy).ne').comp y hn.contDiffAt
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => Real.log (normSq2 (X t))) z := by
    intro z hz
    exact (hlog (X z) (h0 z hz)).comp z ((hX z hz).restrictScalars.contDiffAt)
  have hLevi : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ leviForm2 (fun t => Real.log (normSq2 (X t))) z 1 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h := hL.2.1 ℂ (ComplexVec N) (fun w => Real.log (normSq2 w)) X z 1 (hlog (X z) (h0 z hz')) (hX z hz')
    rw [show (fun t => Real.log (normSq2 (X t))) = (fun w => Real.log (normSq2 w)) ∘ X from rfl, h]
    have hg := ((hGram17 N 0).2 (X z) (h0 z hz')).2 (fderiv ℂ X z 1)
    rw [hg.1]
    exact hg.2.1
  have hM : ∀ z ∈ sphere (0 : ℂ) 1, Real.log (normSq2 (X z)) ≤ 0 := by
    intro z hz
    rw [h1 z hz, Real.log_one]
  intro z hz
  have h := DiscLeviMaximumPrinciple.le_on_closedDisc_of_levi_nonneg hL hG hu hLevi hM z hz
  by_contra hc
  exact absurd h (not_le.mpr (Real.log_pos (not_le.mp hc)))

end ArithmeticCore.Hyperbolic2.AnalyticDiskNormBound
