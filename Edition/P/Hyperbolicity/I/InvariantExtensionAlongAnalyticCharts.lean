/- Reading edition
Uses dual coordinates and normalization by a linear functional to extend locally smooth
functions along analytic charts to smooth scale-invariant functions away from zero.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

private lemma exists_coordinate_map_of_independent {N k : ℕ} (B : Fin k → ComplexVec N)
    (hB : LinearIndependent ℂ B) :
    ∃ Λ : ComplexVec N →L[ℂ] (Fin k → ℂ), ∀ j, Λ (B j) = Pi.single j 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ B)
    (LinearMap.ker_eq_bot.mpr hB.fintypeLinearCombination_injective)
  refine ⟨LinearMap.toContinuousLinearMap g, fun j => ?_⟩
  have h := congrArg (fun h => h (Pi.single j (1 : ℂ))) hg
  simpa using h

private lemma linear_map_ext_on_standard_basis {n : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f g : ComplexVec n →L[ℂ] M} (h : ∀ j, f (restrictToVar j) = g (restrictToVar j)) : f = g := by
  apply ContinuousLinearMap.coe_injective
  refine (Pi.basisFun ℂ (Fin n)).ext fun j => ?_
  simpa [restrictToVar] using h j

private lemma smooth_invariant_normalized_cutoff {N : ℕ} (ℓ : ComplexVec N →L[ℂ] ℂ) (k : ComplexVec N → ℝ)
    (y₀ : ComplexVec N) (r : ℝ) (hk : ContDiff ℝ ∞ k) (hr : r < ‖y₀‖)
    (hZeroOutside : ∀ z, r < dist z y₀ → k z = 0) :
    isScaleInvariantSmooth fun y => k ((ℓ y)⁻¹ • y) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    have hy0 : y ≠ 0 := hy
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hℓ : ℓ y = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hyAux3 : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set R := ‖y₀‖ + r with hR
      have h1 : ∀ᶠ z in 𝓝 y, ‖y‖ / 2 < ‖z‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
      have h2 : ∀ᶠ z in 𝓝 y, ‖ℓ z‖ * R < ‖y‖ / 2 := by
        refine ((continuous_norm.comp ℓ.continuous).mul continuous_const).continuousAt.eventually_lt
          continuousAt_const ?_
        simp [hℓ, hyAux3]
      filter_upwards [h1, h2] with z hDiff23 hz2
      apply hZeroOutside
      by_cases hz : ℓ z = 0
      · simpa [hz, dist_eq_norm] using hr
      · have hpos : 0 < ‖ℓ z‖ := norm_pos_iff.mpr hz
        have hPowLe : R < ‖(ℓ z)⁻¹ • z‖ := by
          rw [norm_smul, norm_inv, lt_inv_mul_iff₀ hpos]
          linarith
        have := norm_sub_norm_le ((ℓ z)⁻¹ • z) y₀
        rw [dist_eq_norm]
        linarith
    · have hp : ContDiffAt ℂ ∞ (fun y => (ℓ y)⁻¹ • y) y :=
        (ℓ.contDiff.contDiffAt.inv hℓ).smul contDiffAt_id
      exact hk.contDiffAt.comp y (hp.restrict_scalars ℝ)
  · refine congrArg k ?_
    by_cases hℓ : ℓ y = 0
    · simp [hℓ]
    · rw [map_smul, smul_eq_mul, smul_smul, mul_inv, mul_assoc, mul_comm (ℓ y)⁻¹ c, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]

theorem galoisCompatibility_holds : TensorValuationExtension := by
  intro N n χ t₀ ψ hχ hB hψ
  obtain ⟨Λ, hΛ⟩ := exists_coordinate_map_of_independent _ hB
  set derivAt := fderiv ℂ χ t₀
  set y₀ := χ t₀ with hy₀
  let ℓ : ComplexVec N →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp Λ
  let L : ComplexVec N →L[ℂ] ComplexVec n :=
    ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj j.succ).comp Λ
  have hEllY : ℓ y₀ = 1 := by
    have := hΛ 0
    simp [chartFrame2] at this
    simp [ℓ, y₀, this]
  have hLY : L y₀ = 0 := by
    have := hΛ 0
    simp [chartFrame2] at this
    ext j
    simp [L, y₀, this, Fin.succ_ne_zero]
  have hBounded : ℓ.comp derivAt = 0 := by
    refine linear_map_ext_on_standard_basis fun j => ?_
    have := hΛ j.succ
    simp [chartFrame2] at this
    simp [ℓ, derivAt, this, (Fin.succ_ne_zero j).symm]
  have hLocalAux2 : L.comp derivAt = ContinuousLinearMap.id ℂ _ := by
    refine linear_map_ext_on_standard_basis fun j => ?_
    have := hΛ j.succ
    simp [chartFrame2, restrictToVar] at this
    ext i
    simp [L, derivAt, restrictToVar, this, Pi.single_apply]
  have hChiDeriv : HasFDerivAt χ derivAt t₀ := hχ.differentiableAt.hasFDerivAt
  set G : ComplexVec n → ComplexVec n := fun t => (ℓ (χ t))⁻¹ • L (χ t)
  have hGAux : ContDiffAt ℂ ω G t₀ := by
    have hChiDiff : ContDiffAt ℂ ω χ t₀ := hχ.contDiffAt
    exact ((ℓ.contDiff.contDiffAt.comp t₀ hChiDiff).inv (by simpa [y₀] using hEllY.symm ▸ one_ne_zero)).smul
      (L.contDiff.contDiffAt.comp t₀ hChiDiff)
  have hG2 : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ (ComplexVec n) : ComplexVec n →L[ℂ] ComplexVec n)) t₀ := by
    have h1 : HasFDerivAt (fun t => ℓ (χ t)) (ℓ.comp derivAt) t₀ := ℓ.hasFDerivAt.comp t₀ hChiDeriv
    have hFirst := (hasDerivAt_inv (show ℓ (χ t₀) ≠ 0 by simp [← hy₀, hEllY])).hasFDerivAt.comp t₀ h1
    have h2 : HasFDerivAt (fun t => L (χ t)) (L.comp derivAt) t₀ := L.hasFDerivAt.comp t₀ hChiDeriv
    refine (hFirst.smul h2).congr_fderiv ?_
    rw [hBounded, hLocalAux2]
    simp [← hy₀, hEllY, hLY]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set H := hGAux.localInverse hG2 hn
  have hHEstimate : ContDiffAt ℂ ω H (G t₀) := hGAux.to_localInverse hG2 hn
  have hleft : ∀ᶠ t in 𝓝 t₀, H (G t) = t := (hGAux.hasStrictFDerivAt' hG2 hn).eventually_left_inverse
  have hGEq13 : G t₀ = L y₀ := by simp [G, ← hy₀, hEllY]
  have hLeftInv5 : H (G t₀) = t₀ := hleft.self_of_nhds
  have hOff2 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ (fun z => ψ (H (L z))) z := by
    have hFamily : Tendsto L (𝓝 y₀) (𝓝 (G t₀)) := by
      rw [hGEq13]; exact L.continuous.tendsto y₀
    have hHeightBound2 : Tendsto H (𝓝 (G t₀)) (𝓝 t₀) := by
      simpa [hLeftInv5] using hHEstimate.continuousAt.tendsto
    have e1 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℂ ω H (L z) := hFamily.eventually (hHEstimate.eventually (by simp))
    have e2 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ ψ (H (L z)) := hFamily.eventually (hHeightBound2.eventually hψ)
    filter_upwards [e1, e2] with z hDiff23 hz2
    exact hz2.comp z (((hDiff23.of_le le_top).restrict_scalars ℝ).comp z (L.contDiff.contDiffAt.restrict_scalars ℝ))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hOff2
  have hNormPos6 : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h => by simp [h] at hEllY
  set ρ := min (r₀ / 2) (‖y₀‖ / 2)
  have hRhoPos2 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have hRhoAux2 : ρ ≤ ‖y₀‖ / 2 := min_le_right _ _
  let β : ContDiffBump y₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  let k : ComplexVec N → ℝ := fun z => β z * ψ (H (L z))
  have hZeroOutside : ∀ z, ρ < dist z y₀ → k z = 0 := fun z hz => by
    simp [k, β.zero_of_le_dist (x := z) (by exact hz.le)]
  have hk : ContDiff ℝ ∞ k := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : dist z y₀ < r₀
    · exact β.contDiff.contDiffAt.mul (hball z hz)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hlt : ρ < dist z y₀ := by linarith [not_lt.mp hz]
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_id.dist continuous_const).continuousAt hlt] with w hw
      exact hZeroOutside w hw
  refine ⟨fun y => k ((ℓ y)⁻¹ • y), smooth_invariant_normalized_cutoff ℓ k y₀ ρ hk (by linarith) hZeroOutside, ?_⟩
  have hChiDiff := hχ.continuousAt
  have hpc : ContinuousAt (fun t => (ℓ (χ t))⁻¹ • χ t) t₀ :=
    ((ℓ.continuous.continuousAt.comp hChiDiff).inv₀ (by simp [← hy₀, hEllY])).smul hChiDiff
  have hPoint4 : Tendsto (fun t => (ℓ (χ t))⁻¹ • χ t) (𝓝 t₀) (𝓝 y₀) := by
    simpa [← hy₀, hEllY] using hpc.tendsto
  have hBounds2 : ∀ᶠ t in 𝓝 t₀, (ℓ (χ t))⁻¹ • χ t ∈ closedBall y₀ (ρ / 2) :=
    hPoint4.eventually (closedBall_mem_nhds y₀ (by linarith))
  filter_upwards [hBounds2, hleft] with t hInBall2 hSq
  have hL : L ((ℓ (χ t))⁻¹ • χ t) = G t := by simp [G]
  simp only [k]
  rw [β.one_of_mem_closedBall hInBall2, hL, hSq, one_mul]

end ArithmeticCore.Hyperbolic2
