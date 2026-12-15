/- Reading edition
Shows radial mollifications of a weakly ∂̄ closed locally integrable function are
independent of radius and converge weakly, concluding such functions agree with smooth
ones.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.S.ScaledRadialMollifierKernels
import P.Hyperbolicity.R.RadialMollifierHolomorphicMean
import P.Hyperbolicity.W.WeakHolomorphicMollification


noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

variable {n : ℕ}

open RadialMollifierKernels RadialMollifierHolomorphicMean WeakHolomorphicMollification

private theorem exists_closedBall_enlarge {Ω : Set (ComplexVec n)} (hOpen23 : IsOpen Ω) {y : ComplexVec n} {r : ℝ} (hr : 0 ≤ r)
    (hy : closedBall y r ⊆ Ω) : ∃ δ > 0, closedBall y (r + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall y r).exists_cthickening_subset_open hOpen23 hy
  exact ⟨δ, hδ, by rwa [cthickening_closedBall hδ.le hr, add_comm] at hsub⟩

private theorem mollify_eq_double_convolution {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) (hIterBase2 : mollifierRegularizesPsh)
    {Ω : Set (ComplexVec n)} (hOpen23 : IsOpen Ω) {u : ComplexVec n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (hOrthogonal11 : ∀ θ, isTestFunctionOn Ω θ → ∀ j, ∫ y in Ω, u y * wirtingerDbar θ y (restrictToVar j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : ComplexVec n} (hy : closedBall y (s + t) ⊆ Ω) :
    mollify4 ρ s (Ω.indicator u) y =
      ∫ x, (∫ z, scaledKernel ρ t y z * scaledKernel ρ s z x) • Ω.indicator u x := by
  obtain ⟨δ, hδ, hComparison16⟩ := exists_closedBall_enlarge hOpen23 (by positivity) hy
  set interiorSet : Set (ComplexVec n) := {z | ∃ ε > 0, closedBall z (s + ε) ⊆ Ω} with hCoreDef
  have hOpen : IsOpen interiorSet := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, hz⟩
    refine ⟨ε / 2, half_pos hε, fun w hw => ⟨ε / 2, half_pos hε, ?_⟩⟩
    refine (closedBall_subset_closedBall' ?_).trans hz
    rw [mem_ball] at hw
    linarith
  have hdiff : DifferentiableOn ℂ (mollify4 ρ s (Ω.indicator u)) interiorSet := by
    rintro z ⟨ε, hε, hz⟩
    exact (mollify_differentiable_of_weak_dbar hρ hOpen23 hu hOrthogonal11 hs
      ((closedBall_subset_closedBall (by linarith)).trans hz)).differentiableWithinAt
  have hball : closedBall y t ⊆ interiorSet := by
    intro z hz
    refine ⟨δ, hδ, (closedBall_subset_closedBall' ?_).trans hComparison16⟩
    rw [mem_closedBall] at hz
    linarith
  have hConv := radial_mollifier_integral_eq_center hIterBase2 hρ hOpen hdiff ht hball
  rw [← integral_scaled_kernel_change_vars ht] at hConv
  rw [← hConv]
  have hsupp : Function.support (scaledKernel ρ t y) ⊆ closedBall y t := by
    intro x hx
    by_contra hx'
    rw [mem_closedBall, not_le] at hx'
    exact hx (scaled_kernel_eq_zero_of_le_dist hρ ht hx'.le)
  have hTsuppBall : tsupport (scaledKernel ρ t y) ⊆ closedBall y t :=
    closure_minimal hsupp isClosed_closedBall
  refine integral_mollify_eq_kernel_swap hρ hOpen23 hu hs
    ((continuous_scaled_kernel hρ t).comp (continuous_const.prodMk continuous_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y t) hsupp) ?_
  refine (cthickening_subset_of_subset s hTsuppBall).trans ?_
  rw [cthickening_closedBall hs.le ht.le]
  simpa [add_comm] using hy

private theorem mollify_eq_of_radii {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) (hIterBase2 : mollifierRegularizesPsh) {Ω : Set (ComplexVec n)}
    (hOpen23 : IsOpen Ω) {u : ComplexVec n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (hOrthogonal11 : ∀ θ, isTestFunctionOn Ω θ → ∀ j, ∫ y in Ω, u y * wirtingerDbar θ y (restrictToVar j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : ComplexVec n} (hy : closedBall y (s + t) ⊆ Ω) :
    mollify4 ρ s (Ω.indicator u) y = mollify4 ρ t (Ω.indicator u) y := by
  rw [mollify_eq_double_convolution hρ hIterBase2 hOpen23 hu hOrthogonal11 hs ht hy,
    mollify_eq_double_convolution hρ hIterBase2 hOpen23 hu hOrthogonal11 ht hs (by rwa [add_comm])]
  simp_rw [scaled_kernel_convolution_comm (ρ := ρ) s t]

private theorem tendsto_mollify_continuous_bounded {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) {ψ : ComplexVec n → ℝ} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (x : ComplexVec n) :
    Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝[>] 0) (𝓝 (ψ x)) := by
  have hContinuous12 : Continuous ρ := hρ.1.continuous
  have hIntegrable28 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  have hlim : Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝 0) (𝓝 (∫ ζ, ρ ζ * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ρ ζ * M) ?_ ?_ (hIntegrable28.mul_const M) ?_
    · exact Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · refine Eventually.of_forall fun ζ => ?_
      have : Continuous fun s : ℝ => ρ ζ * ψ (x + s • ζ) :=
        continuous_const.mul (hψ.comp (continuous_const.add (continuous_id.smul continuous_const)))
      simpa using this.tendsto 0
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

private theorem tendsto_integral_mollify_pairing {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) {Ω : Set (ComplexVec n)}
    (hOpen23 : IsOpen Ω) {u : ComplexVec n → ℂ} (hu : LocallyIntegrableOn u Ω) {ψ : ComplexVec n → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hDomain9 : tsupport ψ ⊆ Ω) :
    Tendsto (fun s => ∫ z, ψ z • mollify4 ρ s (Ω.indicator u) z) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
  obtain ⟨δ, hδ, hComparison16⟩ := hψs.isCompact.exists_cthickening_subset_open hOpen23 hDomain9
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψs
  have hContinuous12 : Continuous ρ := hρ.1.continuous
  have hIntegrable28 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  set C := cthickening δ (tsupport ψ) with hC
  have hCCompact : IsCompact C := hψs.isCompact.cthickening
  set mollified : ℝ → ComplexVec n → ℝ := fun s x => ∫ ζ, ρ ζ * ψ (x + s • ζ) with hPsiDef4
  have hconv : ∀ s, 0 < s → ∀ x, ∫ z, ψ z * scaledKernel ρ s z x = mollified s x := by
    intro s hs x
    simp_rw [scaled_kernel_symm hρ s _ x, mul_comm (ψ _), ← smul_eq_mul]
    exact integral_scaled_kernel_change_vars hs ψ x
  have hbound : ∀ s, 0 < s → s < δ → ∀ x, ‖mollified s x‖ ≤ C.indicator (fun _ => M) x := by
    intro s hs hsδ x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      calc ‖mollified s x‖ ≤ ∫ ζ, ‖ρ ζ * ψ (x + s • ζ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, ρ ζ * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hIntegrable28.mul_const M)
            (Eventually.of_forall fun ζ => ?_)
          simp only
          rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
          exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
        _ = M := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
    · rw [indicator_of_notMem hx, norm_le_zero_iff]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      have hZetaBall : ζ ∈ ball (0 : ComplexVec n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
      have hnot : x + s • ζ ∉ tsupport ψ := by
        intro hmem
        apply hx
        refine mem_cthickening_of_dist_le x (x + s • ζ) δ _ hmem ?_
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
        rw [mem_ball_zero_iff] at hZetaBall
        nlinarith [norm_nonneg ζ]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hCont3 : ∀ s, Continuous (mollified s) := by
    intro s
    refine continuous_of_dominated (bound := fun ζ => ρ ζ * M) (fun x => ?_) (fun x => ?_)
      (hIntegrable28.mul_const M) (Eventually.of_forall fun ζ => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · exact continuous_const.mul (hψ.comp (continuous_id.add continuous_const))
  have hIndInt : IntegrableOn (Ω.indicator u) C :=
    (hu.integrableOn_compact_subset hComparison16 hCCompact).indicator hOpen23.measurableSet
  have hlim : Tendsto (fun s => ∫ x, mollified s x • Ω.indicator u x) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (C.indicator fun x => M * ‖Ω.indicator u x‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s => ((hCont3 s).aestronglyMeasurable).smul
        ((aestronglyMeasurable_indicator_iff hOpen23.measurableSet).2 hu.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul]
      have := hbound s hs.1 hs.2 x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx] at this ⊢
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · rw [indicator_of_notMem hx] at this ⊢
        have h0 : ‖mollified s x‖ = 0 := le_antisymm this (norm_nonneg _)
        simp [h0]
    · exact (integrable_indicator_iff hCCompact.measurableSet).2 (hIndInt.norm.const_mul M)
    · exact Eventually.of_forall fun x =>
        (tendsto_mollify_continuous_bounded hρ hψ hM x).smul_const (Ω.indicator u x)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  rw [integral_mollify_eq_kernel_swap hρ hOpen23 hu hs.1 hψ hψs
    ((cthickening_mono hs.2.le _).trans hComparison16)]
  simp_rw [hconv s hs.1]

theorem weak_dbar_closed_regularity : PointwiseInputConsequenceStep := by
  intro _ hIterBase2 n Ω u hOpen23 hu hOrthogonal11
  obtain ⟨ρ, hρ⟩ := (hIterBase2 n).1
  set T := fun s => mollify4 ρ s (Ω.indicator u) with hT
  have hr : ∀ y, ∃ r : ℝ, y ∈ Ω → 0 < r ∧ closedBall y r ⊆ Ω := by
    intro y
    by_cases hy : y ∈ Ω
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hOpen23 y hy
      exact ⟨ε / 2, fun _ => ⟨half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hb⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose r hr using hr
  set h : ComplexVec n → ℂ := fun y => T (r y / 2) y with hh
  have key : ∀ y ∈ Ω, ∀ s, 0 < s → closedBall y (2 * s) ⊆ Ω → h y = T s y := by
    intro y hy s hs hsub
    obtain ⟨hr0, hrSpec6⟩ := hr y hy
    have hm : 0 < min (r y / 2) s := lt_min (half_pos hr0) hs
    have e1 : T (r y / 2) y = T (min (r y / 2) s) y :=
      mollify_eq_of_radii hρ hIterBase2 hOpen23 hu hOrthogonal11 (half_pos hr0) hm
        ((closedBall_subset_closedBall (by linarith [min_le_left (r y / 2) s])).trans hrSpec6)
    have e2 : T s y = T (min (r y / 2) s) y :=
      mollify_eq_of_radii hρ hIterBase2 hOpen23 hu hOrthogonal11 hs hm
        ((closedBall_subset_closedBall (by linarith [min_le_right (r y / 2) s])).trans hsub)
    simp only [hh]
    rw [e1, e2]
  have hdiff : DifferentiableOn ℂ h Ω := by
    intro hy2 hy0
    obtain ⟨hr0, hrSpec6⟩ := hr hy2 hy0
    have hLocalEq : T (r hy2 / 4) =ᶠ[𝓝 hy2] h := by
      filter_upwards [ball_mem_nhds hy2 (by positivity : 0 < r hy2 / 4)] with y hy
      have hsub : closedBall y (2 * (r hy2 / 4)) ⊆ Ω := by
        refine (closedBall_subset_closedBall' ?_).trans hrSpec6
        rw [mem_ball] at hy
        linarith
      exact (key y (hrSpec6 (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))
        _ (by positivity) hsub).symm
    exact ((mollify_differentiable_of_weak_dbar hρ hOpen23 hu hOrthogonal11 (by positivity)
      ((closedBall_subset_closedBall (by linarith)).trans hrSpec6)).congr_of_eventuallyEq hLocalEq.symm).differentiableWithinAt
  refine ⟨h, hdiff, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => u x - h x) Ω :=
    hu.sub (hdiff.continuousOn.locallyIntegrableOn hOpen23.measurableSet)
  have hz := hOpen23.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [EventuallyEq, ae_restrict_iff' hOpen23.measurableSet]
    filter_upwards [hz] with x hx hxOmega2
    exact sub_eq_zero.1 (hx hxOmega2)
  intro ψ hψ hψs hDomain9
  obtain ⟨δ, hδ, hComparison16⟩ := hψs.isCompact.exists_cthickening_subset_open hOpen23 hDomain9
  have hK : IsCompact (tsupport ψ) := hψs
  have hPsiUInt : Integrable fun x => ψ x • u x := by
    have := (hu.integrableOn_compact_subset hDomain9 hK).continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have hPsiHInt : Integrable fun x => ψ x • h x := by
    have := (hdiff.continuousOn.mono hDomain9).integrableOn_compact (μ := volume) hK
    have := this.continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have hIndicator5 : (fun x => ψ x • Ω.indicator u x) = fun x => ψ x • u x := by
    ext x
    by_cases hx : ψ x = 0
    · simp [hx]
    · rw [indicator_of_mem (hDomain9 (subset_tsupport _ hx))]
  have hconst : Tendsto (fun s => ∫ z, ψ z • T s z) (𝓝[>] 0) (𝓝 (∫ z, ψ z • h z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport ψ
    · simp only
      rw [key z (hDomain9 hz) s hs.1 ((closedBall_subset_cthickening hz _).trans
        ((cthickening_mono (by linarith [hs.2]) _).trans hComparison16))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hlim := tendsto_integral_mollify_pairing hρ hOpen23 hu hψ.continuous hψs hDomain9
  rw [hIndicator5] at hlim
  have heq := tendsto_nhds_unique hlim hconst
  simp only [smul_sub]
  rw [integral_sub hPsiUInt hPsiHInt, heq, sub_self]

end ArithmeticCore.Hyperbolic2
