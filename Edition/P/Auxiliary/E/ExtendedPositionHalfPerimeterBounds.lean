/- Reading edition
Defines planar positions and filtered coordinate sets for extended indices, computes node
and segment images, and bounds half-perimeters for component and node subsets.
-/

module

public import P.Auxiliary.P.PlanarGrowthCoordinateSwaps

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
variable {B V : Type} {D : PlanarGrowthData B}

def indexPosition (D : PlanarGrowthData B) : Q D → EuclideanPlane := Sum.elim D.pos (Sum.elim (fun j =>
    D.pos (D.selectedPoint j)) D.position2)

open Classical in
def indexSet (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inl_not_mem_indexSet (v : V) : (Sum.inl v : V ⊕ Q D) ∉ indexSet V r := by simp [indexSet]
@[simp] theorem inr_mem_indexSet_iff {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ indexSet V r ↔ r q := by simp [indexSet]

theorem indexSet_mono (h : ∀ q, r q → r' q) : indexSet V r ⊆ indexSet V r' := by
  rintro (v | q) hp
  · exact absurd hp (inl_not_mem_indexSet v)
  · exact inr_mem_indexSet_iff.2 (h q (inr_mem_indexSet_iff.1 hp))

theorem extendedPositions_image_indexSet (y : V → EuclideanPlane) : D.extendedPositions y '' (indexSet V r :
    Finset _) = indexPosition D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (inl_not_mem_indexSet v)
    · exact ⟨q, inr_mem_indexSet_iff.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, inr_mem_indexSet_iff.2 hq, rfl⟩

theorem indexPosition_image_bounded (r : Q D → Prop) : Bornology.IsBounded (indexPosition D '' {q | r q}) := (Set.toFinite _).isBounded

theorem nodePoints_bounded (b : B) : Bornology.IsBounded (D.nodePoints b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded

theorem left_node_image_eq_nodePoints (b : B) : indexPosition D '' {q | q.isLeft ∧ auxNode D q = b} = D.nodePoints b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem halfPerimeter_segment_endpoints (j : D.J) : halfSupportIntegral2 (indexPosition D '' {q | q = .inr (.inl j) ∨
    q = .inr (.inr j)}) = D.segmentLength j := by
  rw [PlanarGrowthData.segmentLength, ← halfSupport_pair, halfSupport_eq_halfPerimeter]
  congr 1
  rw [show {q : Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl

theorem halfPerimeter_single_index (q₀ : Q D) : halfSupportIntegral2 (indexPosition D '' {q | q = q₀}) = 0 := by
  rw [show {q : Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, halfPerimeter_singleton]

theorem halfPerimeter_component_indices_le [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Good ε γ₀) (i : D.C) :
    halfSupportIntegral2 (indexPosition D '' {q | auxClass D q = some i}) ≤ halfSupportIntegral2 (D.pos ''
        {a | D.indexOf a = some i}) := by
  refine halfPerimeter_mono ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.selectedPoint j, (hD.hIndexOfEdge j).trans hq, rfl⟩
  · exact nomatch hq

theorem halfPerimeter_node_subset_le [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Good ε γ₀) {b : B} (h : ∀ q, r q → auxNode D q = b) :
    halfSupportIntegral2 (indexPosition D '' {q | r q}) ≤ halfSupportIntegral2 (D.nodePoints b) := by
  rw [← halfPerimeter_convexHull (nodePoints_bounded b)]
  refine halfPerimeter_mono ?_ (isBounded_convexHull.2 (nodePoints_bounded b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.selectedPoint j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.segment_endpoint_mem_region j

end AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
