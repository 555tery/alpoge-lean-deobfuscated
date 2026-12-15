/- Reading edition
Equips approximable families with a metric and proves continuity, Lipschitz, measurability
and integrability properties of local pairings, sandwiching them between Gram pairings and
controlling truncations.
-/

module

public import P.Auxiliary.G.GeneratedFiltrationLocalPairingBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace GeneratedLocalPairing

variable (ξ η : ProjectiveFiltration Λ M) (s : OnePoint K) (z z' : M.F) (x : ApproximableFamily Λ M)

section Density
@[reducible] local instance metricSpaceApproximable : MetricSpace (ApproximableFamily Λ M) := ValuedLattice.toMetricSpace2

private theorem continuous_of_dist_le_sqrt {Y : Type*} [PseudoMetricSpace Y] {F : ApproximableFamily Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(dist2 x y)) : Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim : Tendsto (fun x => dist2 x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C

private theorem continuous_localPairing2 : Continuous (ApproximableFamily.localPairing s z : ApproximableFamily Λ M →
    ℝ) := continuous_of_dist_le_sqrt (norm2 z) fun x y =>
  abs_sub_le_iff.2 ⟨ApproximableFamily.extension_sub_le s z x y, valDist_comm x y ▸ ApproximableFamily.extension_sub_le s z y x⟩

private theorem continuous_indicator : Continuous (Filtration2.indicator2 : ApproximableFamily Λ M →
    ProjectiveFiltration Λ M) := continuous_of_dist_le_sqrt 1 fun x y => by
  rw [← Filtration2.dist_indicator_sq, Real.sqrt_sq dist_nonneg, one_mul]

private theorem le_of_dense2 {F G : ApproximableFamily Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : SaturatedFiltration M), c.generatedFiltration Λ f = Filtration2.indicator2 x →
        F x ≤ G x) (x : ApproximableFamily Λ M) : F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, hApprox, -⟩ := ApproximableFamily.exists_gen_approx_pair x x (half_pos hε)
  exact ⟨_, h _ f _ (generated_filtration_indicator 𝔟 fin f), hApprox.trans_lt (half_lt_self hε)⟩

theorem gram_const_le_localPairing : pairing2 (Filtration2.indicator2 x) (ProjectiveFiltration.constantLift Λ z) ≤
    ApproximableFamily.localPairing s z x := by
  refine le_of_dense2 (continuous_inner2.comp (continuous_indicator.prodMk continuous_const)) (continuous_localPairing2 s z)
    (fun x f c e => ?_) x
  have := local_pairing_add_inner_le_box (Λ := Λ) c f s 0 z
  rwa [e, zero_box, local_pairing_indicator, local_pairing_indicator, ApproximableFamily.extension_zero, zero_add, inner_comm] at this

theorem localPairing_le_gram_fiber : ApproximableFamily.localPairing s z x ≤ pairing2 (Filtration2.indicator2 (x.1 s)) z := by
  have fib : ∀ x : ApproximableFamily Λ M, ProjectiveFiltration.eval2 (Filtration2.indicator2 x) s =
      Filtration2.indicator2 (x.1 s) := fun x => Filtration2.map_indicator ..
  have cont : Continuous fun x : ApproximableFamily Λ M => ProjectiveFiltration.eval2 (Filtration2.indicator2 x) s :=
    (Filtration2.lipschitz_map (ApproximableFamily.ev s) (ApproximableFamily.val_apply2 s)
        (ApproximableFamily.top_apply2 s)).continuous.comp continuous_indicator
  rw [← fib]
  refine le_of_dense2 (continuous_localPairing2 s z) (continuous_inner2.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := local_pairing_le_fiber_inner (Λ := Λ) c f s z
  rwa [e, local_pairing_indicator, inner_comm] at this

theorem localPairing_sub_le_dist_mul : ApproximableFamily.localPairing s z x - ApproximableFamily.localPairing s z' x ≤
    dist z z' * norm2 (Filtration2.indicator2 x) := by
  refine le_of_dense2 ((continuous_localPairing2 s z).sub (continuous_localPairing2 s z'))
    ((continuous_indicator.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := local_pairing_sub_le_dist_mul_norm2 (Λ := Λ) c f s z z'
  rwa [e, local_pairing_indicator, local_pairing_indicator] at this
end Density

theorem continuous_localPairing_left : Continuous fun z : M.F => ApproximableFamily.localPairing s z x := by
  refine (LipschitzWith.of_le_add_mul' (norm2 (Filtration2.indicator2 x)) fun z z' => ?_).continuous
  linarith [localPairing_sub_le_dist_mul s z z' x]

theorem measurable_localPairing_step : Measurable fun a => ApproximableFamily.localPairing s z (ξ.step a) := by
  have hDiffMeasurable : ∀ {y y' : M.F}, y ≤ y' → Measurable fun a => ApproximableFamily.localPairing s y'
      (ξ.step a) - ApproximableFamily.localPairing s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [ApproximableFamily.extension_sub_mono s (ξ.anti hab) h]
  simpa [ApproximableFamily.extension_zero] using (hDiffMeasurable (le_sup_right : 0 ≤ z ⊔ 0)).fun_sub
      (hDiffMeasurable (le_sup_left : z ≤ z ⊔ 0))

theorem integrable_centered_localPairing : Integrable (Filtration2.degreeIntegrand (ApproximableFamily.localPairing s z) ξ) := by
  refine Filtration2.integrable_degreeIntegrand_of_bounds (measurable_localPairing_step ξ s z) ?_ ?_
    fun a => ⟨gram_const_le_localPairing s z _, localPairing_le_gram_fiber s z _⟩
  · simpa only [local_pairing_top, ProjectiveFiltration.constantLift,
      Filtration2.degree_map2] using Filtration2.integrable_centered_inner_step ξ (ProjectiveFiltration.constantLift Λ z)
  · simpa only [local_pairing_top] using! Filtration2.integrable_centered_inner_step (ξ.eval2 s) z

private theorem abs_degreeIntegrand_le {z₁ z z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |Filtration2.degreeIntegrand (ApproximableFamily.localPairing s z) ξ a| ≤ |Filtration2.degreeIntegrand
        (ApproximableFamily.localPairing s z₁) ξ a| + |Filtration2.degreeIntegrand
        (ApproximableFamily.localPairing s z₂) ξ a| := by
  simp only [Filtration2.degreeIntegrand]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [ApproximableFamily.extension_sub_mono s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [ApproximableFamily.extension_sub_mono s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [local_pairing_bot] using ApproximableFamily.extension_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [local_pairing_bot] using ApproximableFamily.extension_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₂

theorem tendsto_localPairing_truncate : Tendsto (fun A : ℝ≥0 => ProjectiveFiltration.localPairing s
    (z.truncate2 A) ξ) atTop (𝓝 (ProjectiveFiltration.localPairing s z ξ)) := by
  simp only [ProjectiveFiltration.localPairing, Filtration2.integratedDegree_eq_integral (integrable_centered_localPairing ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (integrable_centered_localPairing ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => abs_degreeIntegrand_le ξ s (z.truncate_mem_inf_sup_zero A).1
        (z.truncate_mem_inf_sup_zero A).2 a)
    ((integrable_centered_localPairing ξ s _).abs.add (integrable_centered_localPairing ξ s _).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : ApproximableFamily Λ M, Tendsto (fun A : ℝ≥0 => ApproximableFamily.localPairing s
      (z.truncate2 A) x) atTop (𝓝 (ApproximableFamily.localPairing s z x)) := fun x =>
    ((continuous_localPairing_left s x).tendsto z).comp z.tendsto_truncate
  simp only [Filtration2.degreeIntegrand]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

private theorem abs_localPairing_sub_le {R : ℝ} (hz : z.SupportedIn R) (x y : ApproximableFamily Λ M) (h : y ≤ x) :
    |ApproximableFamily.localPairing s z x - ApproximableFamily.localPairing s z y| ≤ R * (val x - val y) := by
  have const : ∀ c (x : ApproximableFamily Λ M), ApproximableFamily.localPairing s (Filtration2.const c : M.F) x =
      c * val x := fun c x => by
    rw [← Filtration2.zero_translate, ApproximableFamily.extension_shift, ApproximableFamily.extension_zero, zero_add]
  have low := ApproximableFamily.extension_sub_mono s h (z := Filtration2.const (-R)) (z' := z) fun a => by
    rw [Filtration2.step_const]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := ApproximableFamily.extension_sub_mono s h (z := z) (z' := Filtration2.const R) fun a => by
    rw [Filtration2.step_const]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith

theorem continuous_localPairing_truncate (A : ℝ≥0) : Continuous (ProjectiveFiltration.localPairing s (z.truncate2 A) :
    ProjectiveFiltration Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(mass2 (ApproximableFamily Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (Filtration2.integratedDegree_sub_le_dist A.coe_nonneg
    (sub_le_dist_of_comparable_bound (abs_localPairing_sub_le s _ (z.truncate_supportedIn A)))
        (integrable_centered_localPairing ξ s _) (integrable_centered_localPairing η s _))

end GeneratedLocalPairing
end LocalModels
end AuxiliaryTheory
