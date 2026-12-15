/- Reading edition
Controls changes in interpolated half-support integrals and derives a uniform integer
penalty extending a constrained valuation lower bound to all extending valuations.
-/

module

public import P.Auxiliary.C.ConvexConstraintsForGradedValuations
public import P.Auxiliary.G.GrowthModelValuationLowerBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowth
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : PlanarGrowthData B} {ε γ₀ G : ℝ} {R : Set EuclideanPlane}

def fiberSumTensor (D : PlanarGrowthData B) (t : D.J → ℝ) : GrowthLabelIndex D → EuclideanPlane := Sum.elim (fun a =>
    D.pos a) fun j => D.segmentPoint j (t j)

theorem label_points_eq_interpolated_points (t : D.J → ℝ) (b : B) : nodePositions (growthLabelNode D)
    (fiberSumTensor D t) b = D.interpolatedPoints t b := by
  ext p
  simp [nodePositions, PlanarGrowthData.interpolatedPoints, growthLabelNode, fiberSumTensor, and_assoc]

theorem interpolated_integral_eq_fiber (t : D.J → ℝ) (b : B) : halfSupportIntegral2 (D.interpolatedPoints t b) =
    Flat.halfSupportIntegral fun h : {h // growthLabelNode D h = b} => fiberSumTensor D t h := by
  rw [halfSupport_eq_halfPerimeter, ← label_points_eq_interpolated_points, nodePositions, Set.image_eq_range]
  rfl

theorem growth_label_node_surjective (hD : D.Good ε γ₀) (hγ : 0 < γ₀) : Function.Surjective (growthLabelNode D) := fun b => by
  obtain ⟨a, rfl⟩ := hD.jet_block_map_eq_top b
  rcases hc : D.indexOf a with _ | i
  · exact ⟨.inl ⟨a, hc⟩, rfl⟩
  · obtain ⟨j, hj⟩ := nonempty_of_sum_ne_zero (hγ.trans_le (hD.hGammaLower i)).ne'
    refine ⟨.inr j, (hD.hNodeOfIndex _ _ (hD.hIndexOfEdge j)).trans ?_⟩
    rw [(mem_filter.1 hj).2, hD.hNodeOfIndex a i hc]

section mem
variable (hD : D.Good ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.nodePoints b ⊆ R)

include hR in
theorem position_mem_region (a : D.A) : D.pos a ∈ R := hR (D.node a) ⟨a, rfl, rfl⟩

include hD hc hR in
theorem segment_endpoint_mem_region (j : D.J) : D.position2 j ∈ R := convexHull_min (hR _) hc (hD.segment_endpoint_mem_region j)

include hD hc hR in
theorem interpolated_label_mem_region (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, fiberSumTensor D (fun j => t j) h ∈ R
  | .inl a => position_mem_region hR a
  | .inr j => hc.lineMap_mem (position_mem_region hR _) (segment_endpoint_mem_region hD hc hR j) (t j).2

def regionLabelPosition (t : D.J → Set.Icc (0 : ℝ) 1) (h : GrowthLabelIndex D) : R := ⟨fiberSumTensor D (fun j =>
    t j) h, interpolated_label_mem_region hD hc hR t h⟩

def symmetricTowerExcess (ψ : GradedValuation R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h) - halfSupportIntegral2
      (D.interpolatedPoints (fun j => t j) b)

end mem

def totalIntegralDrop (D : PlanarGrowthData B) (t : D.J → ℝ) : ℝ := ∑ b, (halfSupportIntegral2 (D.nodePoints b) -
    halfSupportIntegral2 (D.interpolatedPoints t b))

def shift (D : PlanarGrowthData B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (fiberSumTensor D t h) (fiberSumTensor D t' h)

theorem shift_nonneg (t t' : D.J → ℝ) : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg

theorem continuous_shift_left (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)

theorem shift_self (t : D.J → ℝ) : shift D t t = 0 := by simp [shift]

theorem integral_sub_le_pi_mul_shift (t t' : D.J → ℝ) (b : B) :
    |halfSupportIntegral2 (D.interpolatedPoints t b) - halfSupportIntegral2 (D.interpolatedPoints t' b)| ≤ Real.pi * shift D t t' := by
  have h : ∀ h, dist (fiberSumTensor D t h) (fiberSumTensor D t' h) ≤ shift D t t' := fun h =>
    single_le_sum (f := fun h => dist (fiberSumTensor D t h) (fiberSumTensor D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [interpolated_integral_eq_fiber, interpolated_integral_eq_fiber, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨halfSupport_le_of_close _ _ (shift_nonneg t t') fun v => h v,
    halfSupport_le_of_close _ _ (shift_nonneg t t') fun v => dist_comm (fiberSumTensor D t v) _ ▸ h v⟩

theorem continuous_interpolated_integral (b : B) : Continuous fun t : D.J → ℝ => halfSupportIntegral2 (D.interpolatedPoints t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => integral_sub_le_pi_mul_shift t t' b) ?_
  simpa [shift_self] using ((continuous_shift_left t').tendsto t').const_mul Real.pi

theorem continuous_total_integral_drop : Continuous (totalIntegralDrop D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (continuous_interpolated_integral b)

theorem total_integral_drop_le_original (t : D.J → ℝ) : totalIntegralDrop D t ≤ ∑ b, halfSupportIntegral2 (D.nodePoints b) :=
  sum_le_sum fun b _ => sub_le_self _ (interpolated_integral_eq_fiber t b ▸ halfSupport_nonneg _)

variable (F : Flat) (hD : D.Good ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.nodePoints b ⊆ R)

theorem extends_comap_subtype {ψ : GradedValuation R B G} (hψ : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id) :
    ψ.ExtendsTensorValuation (F.toTensorValuation.comap2 Subtype.val) id id := fun T y => hψ T y

theorem valuation_excess_nonneg (hγ : 0 < γ₀) {ψ : GradedValuation R B G} (hψ :
    ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ symmetricTowerExcess hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := growth_label_node_surjective hD hγ b
  have : Nonempty {h // growthLabelNode D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.g_le_nodeCost (extends_comap_subtype F hψ) b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h
  rw [TensorValuation.comap_g, F.g_eq_half_support_integral] at h1
  rw [symmetricTowerExcess, interpolated_integral_eq_fiber, sub_nonneg]
  exact h1

theorem fiber_valuation_le_add_shift (hG : 0 < G) {ψ : GradedValuation R B G} (hψ :
    ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t' h) ≤
      (ψ.I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t h) + shift D (fun j => t j) fun j => t' j := by
  refine (ψ.nodeCost_le_add_sum_dist hG (extends_comap_subtype F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [TensorValuation.comap_d, F.distEq]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (growthLabelNode D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (fiberSumTensor D (fun j => t j) h) (fiberSumTensor D (fun j => t' j) h)).symm

theorem exists_uniform_excess_penalty (hγ : 0 < γ₀) (hG : 0 < G) (T : StructuralData B Z W V X) (y : V → R) {κ e₀ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : GradedValuation R B G),
      IsAdmissibleExtension F (fun b => convexHull ℝ (D.interpolatedPoints (fun j => t j) b)) ψ →
          e₀ + κ * totalIntegralDrop D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : GradedValuation R B G), ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id →
      e₀ - η + κ * totalIntegralDrop D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, symmetricTowerExcess hD hc hR ψ t b := by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰 : Ultrafilter ℕ := .of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ψ', hψ'⟩ := GradedValuation.exists_ultralimit2 hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht : Tendsto (fun n j => (t n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have hPsiRestriction : ψ'.ExtendsTensorValuation F.toTensorValuation Subtype.val id := fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn := fun n => valuation_excess_nonneg F hD hc hR hγ (hψ n) (t n)
  have hTendstoZero : ∀ b, Tendsto (fun n => symmetricTowerExcess hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0) := fun b => by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (e₀ + κ * ∑ b, halfSupportIntegral2 (D.nodePoints b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2 := mul_le_mul_of_nonneg_left (total_integral_drop_le_original (D := D) fun j => t n j) hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n, (ψ n).nonneg2 T y]
  have hI : ∀ b, (ψ'.I b fun h : {h // growthLabelNode D h = b} => regionLabelPosition hD hc hR t' h) ≤
      halfSupportIntegral2 (D.interpolatedPoints (fun j => t' j) b) := fun b => by
    have h1 := ((hTendstoZero b).add (((continuous_interpolated_integral b).tendsto _).comp ht)).add
      (((continuous_shift_left fun j => (t' j : ℝ)).tendsto _).comp ht)
    rw [shift_self, zero_add, add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2 := fiber_valuation_le_add_shift F hD hc hR hG (hψ n) (t n) t' b
    simp only [symmetricTowerExcess, Function.comp, sub_add_cancel]
    exact h2
  have hadm := admissible_of_fiber_hull_bounds F hG hPsiRestriction (growth_label_node_surjective hD hγ)
      (regionLabelPosition hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg halfSupportIntegral2 (label_points_eq_interpolated_points _ b).symm)
  have hCompEval : ∀ b, nodePositions (growthLabelNode D) (Subtype.val ∘ regionLabelPosition hD hc hR t') b =
      D.interpolatedPoints (fun j => t' j) b :=
    label_points_eq_interpolated_points _
  simp only [hCompEval] at hadm
  have hle : ψ'.val T y ≤ e₀ - η + κ * totalIntegralDrop D fun j => t' j := by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((continuous_total_integral_drop.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sum_nonneg fun b (_ : b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]

end AuxiliaryTheory.PlanarValuation.PlanarGrowth
