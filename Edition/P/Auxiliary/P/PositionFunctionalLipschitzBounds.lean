/- Reading edition
Shows the scale functional of a flat valuation equals the width of the point range, and
proves monotonicity, insertion, width-excess and Lipschitz-type displacement bounds for a
position-dependent functional.
-/

module

public import P.Auxiliary.G.GradedFamilyFunctionalEstimates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorPowers
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R : Set EuclideanPlane} {G : ℝ} {F : Flat} {ψ : GradedValuation R B G}

theorem g_eq_width_range (F : Flat) (y : A → EuclideanPlane) : F.g y = halfSupportIntegral2 (Set.range y) := by
  rw [← halfSupport_eq_halfPerimeter]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [TensorValuation.g, F.preservesRelation2 _ _ fun u => hA.elim u, zero_div, Subsingleton.elim y fun _ => 0, halfSupport_const]
  · exact F.g_eq_half_support_integral y

theorem I_mono_range (ψ : GradedValuation R B G) (b : B) {pos : A → R} {pos' : A' → R} (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  choose f hf using fun a => h ⟨a, rfl⟩
  have := ψ.nodeCost_comp_le b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this

section
variable (hG : 0 < G) (h : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
include hG h

private theorem I_insert_le [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (halfSupportIntegral2 (Subtype.val '' insert q (Set.range pos)) - halfSupportIntegral2 (Subtype.val '' Set.range pos)) := by
  have ht := ψ.nodeCost_option_le hG (F := F.toTensorValuation.comap2 Subtype.val) (fun T y => h T y) b pos q
  have hr : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) := by
    ext p
    simp [Option.exists, eq_comm]
  rw [TensorValuation.comap_g, TensorValuation.comap_g, g_eq_width_range, g_eq_width_range, Set.range_comp, Set.range_comp, hr] at ht
  exact (I_mono_range ψ b (hp.trans hr.ge)).trans ht

private theorem I_le_add_of_subset_union [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' + (halfSupportIntegral2 (Subtype.val '' (Set.range pos' ∪ Z)) - halfSupportIntegral2
          (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using I_mono_range ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let combinedPos : A' ⊕ Z → R := Sum.elim pos' Subtype.val
    have hr : Set.range combinedPos = Set.range pos' ∪ Z := by
      rw [Set.Sum.elim_range, Subtype.range_val]
    rw [coe_insert, Set.union_insert] at hp ⊢
    have h1 := I_insert_le hG h b combinedPos q (hr ▸ hp)
    have h2 := ih _ combinedPos hr.le
    rw [hr] at h1
    linarith

theorem I_le_width_add_excess [Nonempty A'] (b : B) {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) (pos : A → R)
    (hp : ∀ a, (pos a : EuclideanPlane) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : EuclideanPlane) ∈ K) :
    ψ.I b pos ≤ halfSupportIntegral2 K + (ψ.I b pos' - halfSupportIntegral2 (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h1 := I_le_add_of_subset_union hG h b pos' (univ.image pos) A pos (by simp)
  have h2 : halfSupportIntegral2 (Subtype.val '' (Set.range pos' ∪ (univ.image pos : Finset R))) ≤ halfSupportIntegral2 K := by
    refine halfPerimeter_mono ?_ hK
    rintro _ ⟨p, ⟨a, rfl⟩ | hp₀, rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith

theorem I_le_add_card_mul_dist (b : B) (pos pos' : A → R) {δ : ℝ} (hd : ∀ a, dist (pos a : EuclideanPlane) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have hm := ψ.nodeCost_le_add_sum_dist hG (F := F.toTensorValuation.comap2 Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [TensorValuation.comap_d, F.distEq, dist_comm]
  exact hd a
end

end AuxiliaryTheory.PlanarValuation.TensorPowers
