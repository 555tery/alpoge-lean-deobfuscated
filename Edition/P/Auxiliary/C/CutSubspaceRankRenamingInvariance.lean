/- Reading edition
Shows that simultaneous local renaming of partition paths preserves the relative rank of
rational matrix combinations of their cut subspaces.
-/

module

public import P.Auxiliary.A.AdmissiblePartitionPathOperations
public import P.Auxiliary.M.MatrixRankModelsAndRayInfima
import P.Auxiliary.C.ColumnImagesAndRelativeDimension

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FiltrationRealization
open SubmoduleModel.Sub

def tagOrderMap {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_sigma_cutSubspace_move {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}
    (h : PartitionFiltrationModel r) (ρ : RankRealization r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → PartitionPath BinaryIndex} (hx : ∀ i, (x i).ImportedChain) (b : ι → ℝ)
    {g : Equiv.Perm (Config BinaryIndex)} (hg : IsLocalRenaming g) :
    ρ.M.rel ((span2 v fun i => cutSubspace ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.topPath, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.topPath, 0⟩)) =
      ρ.M.rel ((span2 v fun i => cutSubspace ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.topPath, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.topPath, 0⟩)) := by
  let val : Tag {y : PartitionPath BinaryIndex // y.ImportedChain} →o Tag (PartitionPath BinaryIndex) := tagOrderMap Subtype.val
  let moveMap : Tag {y : PartitionPath BinaryIndex // y.ImportedChain} →o Tag (PartitionPath BinaryIndex) :=
      tagOrderMap fun y => y.1.move g
  let k₀ : Tag {y : PartitionPath BinaryIndex // y.ImportedChain} := ⟨⟨PartitionPath.topPath, (adapted_chain_top_path ∅).1⟩, 0⟩
  have steps := PartitionRankIntegral.corresponding_sigmaMatrices_sup v fun i =>
      (ρ.pull val val).ray_cuts_correspond (ρ.pull moveMap moveMap) k₀
    (fun y => ⟨shift3 (x i) y, importedChain_shift (hx i) y⟩) 0 (b i)
  have hMoveBound := RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure (c := 1) (fun b a m =>
      (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (PartitionRankIntegral.corresponding_pow_kernel k₀)
  rw [ENNReal.coe_one, one_mul] at hMoveBound
  refine Eq.trans ?_ hMoveBound
  change _ = ρ.M.rel ((span2 v fun i => ρ.cut2 ⟨PartitionPath.topPath.move g, 0⟩ (fun y => (shift3 (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨PartitionPath.topPath.move g, 0⟩)) (pow σ (ρ.K ⟨PartitionPath.topPath.move g, 0⟩))
  simp only [move_top_path, ← shift_move]

end AuxiliaryTheory.PlanarValuation.FiltrationRealization
