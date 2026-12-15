/- Reading edition
Defines systems with bounded Fourier coefficients and proves analytic parametrization,
conditional closedness, coordinate bounds and propagation of polynomial vanishing for
projected cones.
-/

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.MvPowerSeries.Basic
import P.ExplicitBounds.E.ExplicitArithmeticBoundFunctions

section

namespace BoundedFourierSystems

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def fourierMonomial (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def HasFourierExpansion (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * fourierMonomial d ξ) (F ξ)

def IsSumOfRootsOfUnity {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def HasBoundedFourierExpansion (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, HasFourierExpansion H a F ∧ ∀ d, IsSumOfRootsOfUnity ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  hCard19 : Fintype.card σ ≤ B
  cardBound3 : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  hSiegel4 : reduced ⊆ domain
  stageCompat : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  boundedFourier : ∀ s i, HasBoundedFourierExpansion domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ hsMem20 ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' hsMem20
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ hsMem20 ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' hsMem20
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def cone2 : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def HasCompactRatioSuperlevels (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def IsProjectiveImmersion (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def HomogeneousLinearImageRelation : Prop :=
  ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (relationDegreeBound2 B) ∧ ∀ p ∈ X.cone2, eval (L p) P = 0

def DominatedCoordinateRelation : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.IsProjectiveImmersion y → X.HasCompactRatioSuperlevels y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (relationDegreeBound2 B) ∧
      G.coeff (Finsupp.single none (relationDegreeBound2 B)) ≠ 0 ∧ ∀ p ∈ X.cone2,
        eval (fun o => p (o.elim f y)) G = 0

def CoordinateLogHeightComparison : Prop :=
  ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B →
    X.IsProjectiveImmersion y →
  (∀ j, X.HasCompactRatioSuperlevels y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J →
    L) (w : κ → L),
    ∀ p ∈ X.cone2, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + logHeightComparisonConstant B * finrank ℚ L

end BoundedFourierSystems

end

namespace BoundedFourierSystems.System

open MvPolynomial Filter Topology

variable {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    {X : System σ ι S B}
  {y : κ → ι} {f : ι}

def projectedCone (X : System σ ι S B) (y : κ → ι) (f : ι) : Set (Option κ → ℂ) :=
  (fun p o => p (o.elim f y)) '' X.cone2

private def scaledProjection (X : System σ ι S B) (y : κ → ι) (f : ι) (s : S) (x : ℂ × (σ → ℂ)) :
    Option κ → ℂ :=
  fun o => x.1 * X.value s x.2 (o.elim f y)

omit [Fintype κ] in
private theorem scaled_projection_mem_projected_cone {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    scaledProjection X y f s x ∈ X.projectedCone y f :=
  ⟨x.1 • X.value s x.2, ⟨s, x.2, hx, x.1, h0, rfl⟩, rfl⟩

omit [Fintype κ] in
private theorem exists_reduced_projected_parametrization {p : Option κ → ℂ} (hp : p ∈ X.projectedCone y f) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ scaledProjection X y f s x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ := hp
  obtain ⟨s', hsMem20, hXi, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', hsMem20), mul_ne_zero hc hc', hXi, funext fun o => by simp [scaledProjection, h, mul_assoc]⟩

omit [Fintype κ] in
private theorem exists_chart_preimage_for_index {p : Option κ → ℂ} (hp : p ∈ X.projectedCone y f) (s' : S) :
    ∃ x : ℂ × (σ → ℂ), x.2 ∈ X.domain ∧ scaledProjection X y f s' x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩ := hp
  obtain ⟨hsMem20, hXi, c', -, h⟩ := X.conjugate s s' ξ hξ
  exact ⟨(c * c', hsMem20), hXi, funext fun o => by simp [scaledProjection, h, mul_assoc]⟩

private theorem analytic_at_chart (hAnalytic2 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S)
    {x : ℂ × (σ → ℂ)}
    (hx : x.2 ∈ X.domain) : AnalyticAt ℂ (scaledProjection X y f s) x :=
  AnalyticAt.pi fun o => analyticAt_fst.mul
    ((analyticAt_pi_iff.1 (hAnalytic2 s _ hx) (o.elim f y)).comp analyticAt_snd)

omit [Fintype κ] in
private theorem eventually_chart_mem_projected_cone {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, scaledProjection X y f s z ∈ X.projectedCone y f := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using scaled_projection_mem_projected_cone h1
      h2

private theorem norm_chart_comp_some (s : S) (x : ℂ × (σ → ℂ)) :
    ‖scaledProjection X y f s x ∘ some‖ = ‖x.1‖ * ‖X.value s x.2 ∘ y‖ :=
  norm_smul x.1 (X.value s x.2 ∘ y)

omit [Fintype κ] in
private theorem norm_chart_none (s : S) (x : ℂ × (σ → ℂ)) :
    ‖scaledProjection X y f s x none‖ = ‖x.1‖ * ‖X.value s x.2 f‖ :=
  norm_mul _ _

private theorem HasCompactRatioSuperlevels.selected_value_ne_zero (hf : X.HasCompactRatioSuperlevels y f) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    X.value s ξ ∘ y ≠ 0 := fun h => by
  obtain ⟨K, -, -, h1, h2⟩ := hf s 1 one_pos
  exact h1 ξ (h2 ξ hξ (by simp [h])) h

private theorem exists_pos_lower_bound_on_compact (hAnalytic2 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S)
    {K : Set (σ → ℂ)}
    (hK : IsCompact K) (hd : K ⊆ X.domain) (h : ∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) :
    ∃ m > (0 : ℝ), ∀ ξ ∈ K, m ≤ ‖X.value s ξ ∘ y‖ :=
  hK.exists_forall_le' (continuousOn_pi.2 fun l =>
    continuousOn_pi.1 ((hAnalytic2 s).continuousOn.mono hd) (y l)).norm fun ξ hξ => norm_pos_iff.2 (h ξ hξ)

theorem exists_immersive_chart_of_dominates (hAnalytic2 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (hy : X.IsProjectiveImmersion y) {j : ι}
    (hf : X.HasCompactRatioSuperlevels y j) :
    ∀ p ∈ X.projectedCone y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧
      φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.projectedCone y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := exists_reduced_projected_parametrization hp
  have hd := X.hSiegel4 hξ
  refine ⟨scaledProjection X y f s, (c, ξ), analytic_at_chart hAnalytic2 s hd, rfl, eventually_chart_mem_projected_cone hc hd, ?_⟩
  rintro ⟨a, w⟩ hWitness
  have hg : ∀ i, HasFDerivAt (fun z => X.value s z i) (fderiv ℂ (fun z => X.value s z i) ξ) ξ :=
    fun i =>
    (analyticAt_pi_iff.1 (hAnalytic2 s _ hd) i).differentiableAt.hasFDerivAt
  have hφ := hasFDerivAt_pi.2 fun o : Option κ => (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).mul
    ((hg (o.elim f y)).comp (c, ξ) hasFDerivAt_snd)
  have hrel : ∀ l, c * fderiv ℂ (fun z => X.value s z (y l)) ξ w + X.value s ξ (y l) * a = 0 :=
    fun l => by
    have := congrFun hWitness l
    rw [show fderiv ℂ (scaledProjection X y f s) (c, ξ) = _ from hφ.fderiv] at this
    simpa using this
  have hw : w = 0 := hy s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    have := (hg (y l)).comp_hasDerivAt_of_eq 0 hl (by simp)
    have hc' : c ≠ 0 := hc
    refine this.congr_deriv ?_
    field_simp
    linear_combination hrel l
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hf.selected_value_ne_zero s hξ)
  have ha : a = 0 := by simpa [hw, show X.value s ξ (y l) ≠ 0 from hl] using hrel l
  rw [ha, hw, Prod.mk_zero_zero]

theorem exists_analytic_projected_parametrization (hAnalytic2 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hy : X.IsProjectiveImmersion y)
    (hf : X.HasCompactRatioSuperlevels y f) :
    ∀ p ∈ X.projectedCone y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧
      φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.projectedCone y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 :=
  exists_immersive_chart_of_dominates hAnalytic2 hy hf

theorem mem_of_closure_of_coord_ne_zero (hAnalytic2 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (o : Option κ)
    (hf : X.HasCompactRatioSuperlevels y (o.elim f y)) :
      ∀ p ∈ closure (X.projectedCone y f), p o ≠ 0 → p ∈ X.projectedCone y f := by
  intro p hp h0
  have hn := norm_pos_iff.2 h0
  obtain ⟨δ, hδ, hDeltaMulNormLt⟩ : ∃ δ > (0 : ℝ), δ * ‖p ∘ some‖ < ‖p o‖ :=
    ⟨‖p o‖ / (‖p ∘ some‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  choose K hK hd h1 h2 using fun s => hf s δ hδ
  choose m hm hmAux2 using fun s => exists_pos_lower_bound_on_compact hAnalytic2 s (hK s) (hd s) (h1 s)
  have hcont : Continuous fun q : Option κ → ℂ => ‖q ∘ some‖ :=
    (continuous_pi fun l => continuous_apply (some l)).norm
  have hU : IsOpen {q : Option κ → ℂ | δ * ‖q ∘ some‖ < ‖q o‖ ∧ ‖q ∘ some‖ < ‖p ∘ some‖ + 1} :=
    (isOpen_lt (continuous_const.mul hcont) (continuous_apply o).norm).inter
      (isOpen_lt hcont continuous_const)
  have hT : IsCompact (⋃ s,
    scaledProjection X y f s '' (Metric.closedBall 0 ((‖p ∘ some‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (analytic_at_chart hAnalytic2 s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨hDeltaMulNormLt, lt_add_one _⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact scaled_projection_mem_projected_cone (left_ne_zero_of_mul h0) (hd s hx.2)
  · rintro q ⟨⟨hLeftCond, hRightCond⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced_projected_parametrization hq
    rw [norm_chart_comp_some] at hLeftCond hRightCond
    rw [scaledProjection, norm_mul, mul_left_comm] at hLeftCond
    have hxK := h2 s _ hx (le_of_mul_le_mul_left hLeftCond.le (norm_pos_iff.2 hc))
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (hmAux2 s _ hxK) (norm_nonneg _)).trans hRightCond.le

theorem mem_of_closure_of_none_ne_zero (hAnalytic2 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (hf : X.HasCompactRatioSuperlevels y f) :
    ∀ p ∈ closure (X.projectedCone y f), p none ≠ 0 → p ∈ X.projectedCone y f :=
  mem_of_closure_of_coord_ne_zero hAnalytic2 none hf

theorem exists_bound8 (hAnalytic2 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hf : X.HasCompactRatioSuperlevels y f) :
    ∃ C : ℝ, ∀ p ∈ X.projectedCone y f, ‖p none‖ ≤ C * ‖p ∘ some‖ := by
  have key : ∀ s, ∃ C : ℝ, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖ := fun s => by
    obtain ⟨K, hK, hd, h1, h2⟩ := hf s 1 one_pos
    obtain ⟨m, hm, hmAux2⟩ := exists_pos_lower_bound_on_compact hAnalytic2 s hK hd h1
    obtain ⟨C, hC⟩ :=
      hK.exists_bound_of_continuousOn (continuousOn_pi.1 ((hAnalytic2 s).continuousOn.mono hd) f)
    refine ⟨max 1 (|C| / m), fun ξ hξ => ?_⟩
    by_cases h : 1 * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖
    · have hValueEstimate := h2 ξ hξ h
      calc ‖X.value s ξ f‖ ≤ |C| / m * m := by
            rw [div_mul_cancel₀ _ hm.ne']; exact (hC ξ hValueEstimate).trans (le_abs_self C)
        _ ≤ _ := mul_le_mul (le_max_right _ _) (hmAux2 ξ hValueEstimate) hm.le (by positivity)
    · exact (not_le.1 h).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  choose C hC using key
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨D, fun p hp => ?_⟩
  obtain ⟨s, x, -, hx, rfl⟩ := exists_reduced_projected_parametrization hp
  rw [norm_chart_comp_some, norm_chart_none, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hC s _ hx).trans
    (mul_le_mul_of_nonneg_right (hD ⟨s, rfl⟩) (norm_nonneg _))) (norm_nonneg _)

theorem vanishes_on_cone_of_eventually (hAnalytic2 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (G : MvPolynomial (Option κ) ℂ) :
    ∀ p ∈ X.projectedCone y f, (∀ᶠ q in 𝓝[X.projectedCone y f] p, eval q G = 0) → ∀ q ∈ X.projectedCone y f,
      eval q G = 0 := by
  intro p hp hG q hq
  obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced_projected_parametrization hp
  obtain ⟨z, hz, rfl⟩ := exists_chart_preimage_for_index hq s
  have hd := X.hSiegel4 hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (scaledProjection X y f s x) G) (Set.univ ×ˢ X.domain) :=
    fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (analytic_at_chart hAnalytic2 s hx.2)
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(analytic_at_chart hAnalytic2 s hd).continuousAt, eventually_chart_mem_projected_cone hc hd⟩).eventually hG)
        ⟨Set.mem_univ _, hz⟩

end BoundedFourierSystems.System
