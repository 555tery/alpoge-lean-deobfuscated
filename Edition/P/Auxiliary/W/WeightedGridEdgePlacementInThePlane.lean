/- Reading edition
Constructs finite planar label sets and grid edge assignments with prescribed boundary
separation, bounded diameter, controlled boundary error, and a weighted distance estimate.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts
public import P.Auxiliary.D.DyadicApproximationsBySignNetworks
import P.Auxiliary.B.BoxedLatticeCoordinateEstimates

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion

def orderedCellSides : Fin 4 → CellSide := ![(0, false), (1, false), (0, true), (1, true)]

def pairedCellSide (i : Fin 4) (b : Bool) : CellSide := orderedCellSides (SignedSumProduct.homogeneous_vanish_of_generic i b)

open ShiftedBoxes in
private theorem paired_edges_forward_step_either_way {g : ℕ} (s : ImportedHeightTransferSite g) (i : Fin 4) :
    ForwardStep (fineCoordinates (cellEdge s (pairedCellSide i false))) (fineCoordinates (cellEdge s (pairedCellSide i true))) ∨
      ForwardStep (fineCoordinates (cellEdge s (pairedCellSide i true))) (fineCoordinates (cellEdge s (pairedCellSide i false))) := by
  fin_cases i <;> simp [ForwardStep, fineCoordinates, cellEdge, pairedCellSide, orderedCellSides,
      SignedSumProduct.homogeneous_vanish_of_generic] <;> omega

theorem exists_weighted_grid_edge_placement (κ : ℕ) : ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane)
    (hm : Compatibility κ → Λ), Function.Injective pos ∧ (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : ImportedHeightTransferSite (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : GridEdge (κ * h) → Λ,
      ∑ s, ∑ i, load s i * dist (pos (π (cellEdge s (pairedCellSide i false)))) (pos (π (cellEdge s (pairedCellSide i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (boundaryEdge e))) (pos (hm (coarsenBoundary e))) ≤ 3 := by
  refine ⟨ShiftedBoxes.gradedFamily κ, inferInstance, inferInstance, fun p => ShiftedBoxes.stageFactor p, fun e =>
      ⟨_, ShiftedBoxes.base_mem_square e⟩,
    ShiftedBoxes.stageFactor_injective.comp Subtype.val_injective, ShiftedBoxes.dist_paired_base_eq, fun p q =>
        ?_, fun h hh load hl => ?_⟩
  · linarith [ShiftedBoxes.dist_le_of_mem_square p.2 q.2]
  · obtain ⟨t, ht, htSpec⟩ := ShiftedBoxes.exists_shift_weighted_dist_le hh
      (fun w : ImportedHeightTransferSite (κ * h) × Fin 4 => ShiftedBoxes.fineCoordinates (cellEdge w.1 (pairedCellSide w.2 false)))
      (fun w => ShiftedBoxes.fineCoordinates (cellEdge w.1 (pairedCellSide w.2 true))) (fun w =>
          paired_edges_forward_step_either_way w.1 w.2)
      (fun w => load w.1 w.2) fun w => hl w.1 w.2
    refine ⟨fun e => ⟨_, ShiftedBoxes.box_fine_coordinates_mem_square ht e⟩, ?_, fun e => ?_⟩
    · simpa only [Fintype.sum_prod_type] using htSpec
    · linarith [ShiftedBoxes.dist_box_fine_base_le_one ht e]

end TensorWordExpansion

end AuxiliaryTheory
