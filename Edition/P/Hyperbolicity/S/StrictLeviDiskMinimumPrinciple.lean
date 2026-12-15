/- Reading edition
Uses nonnegativity of second directional derivatives at local minima to show that strictly
negative interior Levi form and nonnegative boundary values imply nonnegativity throughout
the disk.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.StrictDiskMinimumPrinciple

private lemma second_deriv_nonneg_of_localMin {v : ℂ → ℝ} {z : ℂ} (hWitness : ContDiffAt ℝ 2 v z) (hLocalMin2 : IsLocalMin v z)
    (w : ℂ) : 0 ≤ fderiv ℝ (fderiv ℝ v) z w w := by
  set φ : ℝ → ℝ := fun t => v (z + t • w)
  have hEventuallySmooth : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 v y := hWitness.eventually (by simp)
  have hlc : Continuous (fun t : ℝ => z + t • w) := by fun_prop
  have hTendsto : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) := by
    simpa using hlc.tendsto 0
  have hLineDeriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add z
  have hDerivEq : deriv φ =ᶠ[𝓝 0] fun t => fderiv ℝ v (z + t • w) w := by
    filter_upwards [hTendsto.eventually hEventuallySmooth] with t ht
    have hd : DifferentiableAt ℝ v (z + t • w) := ht.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (hLineDeriv t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hWitness.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hSecondDeriv : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w) w) (fderiv ℝ (fderiv ℝ v) z w w) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) (z + (0 : ℝ) • w) := by
      simpa using hfd.hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • w)) (fderiv ℝ (fderiv ℝ v) z w) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 (hLineDeriv 0)
    have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
    simpa using h4
  have hφ2 : deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ v) z w w := by
    rw [hDerivEq.deriv_eq]; exact hSecondDeriv.deriv
  by_contra hneg
  push Not at hneg
  have hφ1 : deriv φ 0 = 0 := by
    rw [hDerivEq.eq_of_nhds]; simp [hLocalMin2.fderiv_eq_zero]
  have hcont : ContinuousAt φ 0 := by
    have : ContinuousAt v (z + (0 : ℝ) • w) := by simpa using hWitness.continuousAt
    exact ContinuousAt.comp (g := v) (f := fun t : ℝ => z + t • w) (x := (0 : ℝ)) this hlc.continuousAt
  have hmax : IsLocalMax φ 0 := isLocalMax_of_deriv_deriv_neg (by rw [hφ2]; exact hneg) hφ1 hcont
  have hPhiMin : IsLocalMin φ 0 := by
    have hm : IsLocalMin v (z + (0 : ℝ) • w) := by simpa using hLocalMin2
    exact IsLocalMin.comp_continuous (g := fun t : ℝ => z + t • w) (b := (0 : ℝ)) hm hlc.continuousAt
  have hconst : ∀ᶠ t in 𝓝 (0 : ℝ), φ t = φ 0 := by
    filter_upwards [hmax, hPhiMin] with t h1 h2 using le_antisymm h1 h2
  have hDerivZero : deriv φ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventually_nhds] with t ht
    have : φ =ᶠ[𝓝 t] fun _ => φ 0 := ht
    rw [this.deriv_eq]; simp
  have : deriv (deriv φ) 0 = 0 := by rw [hDerivZero.deriv_eq]; simp
  linarith

theorem nonneg_on_disk_of_levi_neg {v : ℂ → ℝ} {r : ℝ} (hWitness : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z)
    (hc : ContinuousOn v (closedBall 0 r)) (hneg : ∀ z ∈ ball (0 : ℂ) r, leviForm2 v z 1 < 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z) : ∀ z ∈ closedBall (0 : ℂ) r, 0 ≤ v z := by
  intro z hz
  by_contra hlt
  push Not at hlt
  obtain ⟨z₀, hz₀, hLocalMin2⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn ⟨z, hz⟩ hc
  have hvNeg : v z₀ < 0 := lt_of_le_of_lt (hLocalMin2 hz) hlt
  have hzZeroBall : z₀ ∈ ball (0 : ℂ) r := by
    rcases (mem_closedBall.1 hz₀).lt_or_eq with h | h
    · exact mem_ball.2 h
    · exact absurd (hb z₀ (mem_sphere.2 h)) (not_le.2 hvNeg)
  have hloc : IsLocalMin v z₀ :=
    hLocalMin2.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hzZeroBall) ball_subset_closedBall)
  have h1 := second_deriv_nonneg_of_localMin (hWitness z₀ hzZeroBall) hloc 1
  have h2 := second_deriv_nonneg_of_localMin (hWitness z₀ hzZeroBall) hloc (I • 1)
  have h3 := hneg z₀ hzZeroBall
  unfold leviForm2 at h3
  linarith

end ArithmeticCore.Hyperbolic2.StrictDiskMinimumPrinciple
