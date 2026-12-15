/- Reading edition
Constructs finite configurations inside nonempty compact convex planar sets that contain
prescribed finite samples and satisfy growth conditions with a uniform positive lower
bound.
-/

module

public import P.Auxiliary.G.GradedFamilyFunctionalEstimates
import P.Auxiliary.E.ExposedPointSupportApproximation
import P.Auxiliary.D.DirectionalSupportLossWeights

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B : Type} [Fintype B] [DecidableEq B]

structure PlanarGrowthData (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [fintypeA : Fintype A]
  [decidableEqA : DecidableEq A]
  [fintypeC : Fintype C]
  [decidableEqC : DecidableEq C]
  [fintypeJ : Fintype J]
  [decidableEqJ : DecidableEq J]
  node : A → B
  pos : A → EuclideanPlane
  indexOf : A → Option C
  nodeOf : C → B
  selectedPoint : J → A
  component3 : J → C
  position2 : J → EuclideanPlane
  γ : J → ℝ
  pt : B → Bool

attribute [instance] PlanarGrowthData.fintypeA PlanarGrowthData.decidableEqA PlanarGrowthData.fintypeC
    PlanarGrowthData.decidableEqC PlanarGrowthData.fintypeJ PlanarGrowthData.decidableEqJ

namespace PlanarGrowthData
variable (D : PlanarGrowthData B)

def nodePoints (b : B) : Set EuclideanPlane := nodePositions D.node D.pos b
def segmentNode (j : D.J) : B := D.node (D.selectedPoint j)
def segmentLength (j : D.J) : ℝ := dist (D.pos (D.selectedPoint j)) (D.position2 j)
def clusterWeight (i : D.C) : ℝ := ∑ j with D.component3 j = i, D.γ j
def segmentPoint (j : D.J) (t : ℝ) : EuclideanPlane := AffineMap.lineMap (D.pos (D.selectedPoint j)) (D.position2 j) t
def interpolatedPoints (t : D.J → ℝ) (b : B) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = b ∧ D.indexOf a = none} ∪ (fun j => D.segmentPoint j (t j)) '' {j | D.segmentNode j = b}
def combined_hypotheses (i : D.C) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = D.nodeOf i ∧ D.indexOf a ≠ some i} ∪ D.position2 '' {j | D.component3 j = i}
def IsRetained (a : D.A) : Prop := D.indexOf a ≠ none ∨ D.pt (D.node a) = true

structure Good (ε γ₀ : ℝ) : Prop where
  jet_block_map_eq_top : Function.Surjective D.node
  hNodeOfIndex : ∀ a i, D.indexOf a = some i → D.node a = D.nodeOf i
  hIndexOfEdge : ∀ j, D.indexOf (D.selectedPoint j) = some (D.component3 j)
  pointFalse : ∀ i, D.pt (D.nodeOf i) = false
  halfSupportIntegral_zero_of_pt : ∀ b, D.pt b = true → halfSupportIntegral2 (D.nodePoints b) = 0
  segment_endpoint_mem_region : ∀ j, D.position2 j ∈ convexHull ℝ (D.nodePoints (D.segmentNode j))
  residueCount_pos : ∀ j, 0 < D.segmentLength j
  gamma_nonneg : ∀ j, 0 ≤ D.γ j
  hGammaLower : ∀ i, γ₀ ≤ D.clusterWeight i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    halfSupportIntegral2 (D.nodePoints b) - ∑ j with D.segmentNode j = b, t j * D.γ j ≤ halfSupportIntegral2 (D.interpolatedPoints t b)
  rem : ∀ i, halfSupportIntegral2 (D.combined_hypotheses i) ≤ halfSupportIntegral2 (D.nodePoints (D.nodeOf i)) - D.clusterWeight i
  small : ∑ i, halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i}) ≤ ε
  scheme_base_of_smooth_curve_inputs : ∀ b, (∃ a, D.node a = b ∧ D.IsRetained a) ∧
      halfSupportIntegral2 (D.nodePoints b) - ε ≤ halfSupportIntegral2 (D.pos '' {a | D.node a = b ∧ D.IsRetained a})

end PlanarGrowthData

section PlanarGrowth2
open PlanarSupport2
variable {K : B → Set EuclideanPlane} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlane}

private theorem exists_ball_assignment (hC : SeparatedApproximation K ε P r γ₀) (V : B → Finset EuclideanPlane) :
    ∃ indexOf : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, indexOf a = some i ↔ a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r := by
  classical
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r := ⟨i, hi⟩
    have huniq : ∀ i' : Σ b, P b, a.1 = i'.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i'.2 : EuclideanPlane) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl : b = b' := hi.1.symm.trans hb'
      by_contra hNonzero
      have hDistinctPair := hC.separated3 b p' hp' p hp fun hpp => hNonzero (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2 : EuclideanPlane), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]

private theorem exists_growth_data_of_samples (hC : SeparatedApproximation K ε P r γ₀) (hε : 0 < ε) (hK : ∀ b, Bornology.IsBounded (K b))
    (V : B → Finset EuclideanPlane) (hNonzero : ∀ b, (V b).Nonempty) (hPSubsetV : ∀ b, P b ⊆ V b) (hVK : ∀ b,
        (V b : Set EuclideanPlane) ⊆ K b)
    (hSampleLowerBound : ∀ b, halfSupportIntegral2 (K b) - γ₀ ≤ halfSupportIntegral2 (V b)) (hout : ∀ b,
        ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : PlanarGrowthData B, D.Good ε γ₀ ∧ ∀ b, D.nodePoints b = V b := by
  classical
  obtain ⟨indexOf, hcap⟩ := exists_ball_assignment hC V
  let pos : (Σ b, V b) → EuclideanPlane := fun a => a.2
  have hPosMem : ∀ a : Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have hFiberImage : ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have hFstSurjective : Function.Surjective (Sigma.fst : (Σ b, V b) → B) := fun b => ⟨⟨b, _, (hNonzero b).choose_spec⟩, rfl⟩
  have hFiberMem : ∀ (i : Σ b, P b) a, a ∈ outsideClass Sigma.fst indexOf Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2 : EuclideanPlane) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => exists_support_selector pos (Set.toFinite {a : Σ b, V b | a.1 = b}) (hFstSurjective b)
  choose x hx using fun i : Σ b, P b => exists_support_selector pos (Set.toFinite (outsideClass Sigma.fst indexOf Sigma.fst i)) <|
    let ⟨q, hq, hOutsideBall⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (hFiberMem _ _).2 ⟨rfl, hOutsideBall⟩⟩
  have hM : SupportSelectors Sigma.fst pos indexOf Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.finite_pairs (node := Sigma.fst) (indexOf := indexOf) (nodeOf := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst indexOf Sigma.fst)
  let D : PlanarGrowthData B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst indexOf Sigma.fst, node := Sigma.fst, pos := pos,
      indexOf := indexOf, nodeOf := Sigma.fst, selectedPoint := Pair.selectedPoint, component3 :=
          Pair.classIndex, position2 := fun j => pos j.outsidePoint,
      γ := fun j => j.lossWeight pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ : ∀ i, D.clusterWeight i = halfSupportIntegral2 (D.nodePoints i.1) - halfSupportIntegral2
      (pos '' outsideClass Sigma.fst indexOf Sigma.fst i) := hM.sum_weights_eq_integral_sub
  have hIntegralZeroOfSubsingleton : ∀ b, (K b).Subsingleton → halfSupportIntegral2 (D.nodePoints b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := hNonzero b
    have hsub : (V b : Set EuclideanPlane).Subsingleton := hb.anti (hVK b)
    exact (congrArg halfSupportIntegral2 ((hFiberImage b).trans (hsub.eq_singleton_of_mem hq))).trans (halfPerimeter_singleton q)
  have hPointSpec : ∀ b p (hp : p ∈ P b), D.IsRetained ⟨b, p, hPSubsetV b hp⟩ := fun b p hp => Or.inl <| by
    have : indexOf ⟨b, p, hPSubsetV b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨hFstSurjective, hM.hNodeOfIndex, Pair.selected_class_eq, fun i => ?_, fun b hb =>
      hIntegralZeroOfSubsingleton b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.averaged_pair_nonneg, fun i => ?_, fun t _ b => hM.ratio_scalar_descends t b, fun i => ?_, ?_,
    fun b => ?_⟩, hFiberImage⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.outsidePoint, j.outside_mem.1.trans (hM.selected_node_eq j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((hFiberMem _ _).1 j.outside_mem).2 ?_
    exact (show pos j.selectedPoint = pos j.outsidePoint from heq) ▸ ((hcap _ _).1 j.selected_class_eq).2
  ·
    have hCommute13 : halfSupportIntegral2 (pos '' outsideClass Sigma.fst indexOf Sigma.fst i) ≤
        halfSupportIntegral2 (K i.1 \ Metric.ball i.2 r) := by
      refine halfPerimeter_mono ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((hFiberMem _ _).1 ha).1 ▸ hPosMem a, ((hFiberMem _ _).1 ha).2⟩
    have hV : halfSupportIntegral2 (D.nodePoints i.1) = halfSupportIntegral2 (V i.1) := congrArg halfSupportIntegral2 (hFiberImage i.1)
    linarith [hγ i, hC.importedHeightGapProof i.1 i.2 i.2.2, hSampleLowerBound i.1]
  ·
    have hCommute13 : D.combined_hypotheses i = pos '' outsideClass Sigma.fst indexOf Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.outsidePoint, j.outside_mem, rfl⟩
    rw [hCommute13, hγ, sub_sub_cancel]
  ·
    have hFiberBound : ∀ i : Σ b, P b, halfSupportIntegral2 (pos '' {a | indexOf a = some i}) ≤ Real.pi * r := fun i => by
      have h := halfPerimeter_le_of_near (K := pos '' {a | indexOf a = some i}) (K' := {(i.2 : EuclideanPlane)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [halfPerimeter_singleton, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => hFiberBound i).trans ?_
    simpa using hC.small
  ·
    have hPosImageBounded : Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.IsRetained a}) := (Set.toFinite _).isBounded
    by_cases hb : (K b).Subsingleton
    · obtain ⟨a, rfl⟩ := hFstSurjective b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [hIntegralZeroOfSubsingleton _ hb, halfPerimeter_nonneg hPosImageBounded]⟩
    · obtain ⟨⟨p, hp⟩, hFullPoint⟩ := hC.full b hb
      have h1 : halfSupportIntegral2 (D.nodePoints b) ≤ halfSupportIntegral2 (K b) :=
          halfPerimeter_mono ((hFiberImage b).subset.trans (hVK b)) (hK b)
      have h2 : halfSupportIntegral2 (P b) ≤ halfSupportIntegral2 (pos '' {a | a.1 = b ∧ D.IsRetained a}) :=
        halfPerimeter_mono (fun q hq => ⟨⟨b, q, hPSubsetV b hq⟩, ⟨rfl, hPointSpec b q hq⟩, rfl⟩) hPosImageBounded
      exact ⟨⟨_, rfl, hPointSpec b p hp⟩, by linarith⟩

end PlanarGrowth2

theorem exists_uniform_growth_data (K : B → Set EuclideanPlane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset EuclideanPlane, (∀ b, (S b : Set EuclideanPlane) ⊆ K b) →
      ∃ D : PlanarGrowthData B, D.Good ε γ₀ ∧ ∀ b, (S b : Set EuclideanPlane) ⊆ D.nodePoints b ∧ D.nodePoints b ⊆ K b := by
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := PlanarSupport2.exists_separated_approximation K hK' hε
  refine ⟨γ₀, hC.gammaZero_pos, fun S hS => ?_⟩
  choose V hNonzero hSSubsetV hPSubsetV hVK hSampleLowerBound hout using hC.exists_finite_enlargement hK' S hS
  obtain ⟨D, hD, hFiberImage⟩ := exists_growth_data_of_samples hC hε (fun b =>
      (hK b).2.1.isBounded) V hNonzero hPSubsetV hVK hSampleLowerBound hout
  exact ⟨D, hD, fun b => hFiberImage b ▸ ⟨coe_subset.2 (hSSubsetV b), hVK b⟩⟩

end AuxiliaryTheory.PlanarValuation
