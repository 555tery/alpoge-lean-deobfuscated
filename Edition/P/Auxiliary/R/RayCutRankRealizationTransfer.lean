/- Reading edition
Transfers relative dimensions of ray cuts between rank realizations and identifies the
dimension of a filtration column span with the ray cut rank.
-/

module

public import P.Auxiliary.P.PartitionRayCutRankIntegral

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionRankIntegral
open SubmoduleModel SubmoduleModel.Sub

variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex}
    {A : CoordinateExtension r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

def tagOrderMap {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_rayCut_eq_across_realizations (ρ : RankRealization r) (ρ' : RankRealization A.r) (v : Matrix σ ι ℚ) {x : ι →
    PartitionPath BinaryIndex} (hx : ∀ i, IsAdmissible I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((span2 v fun i => pathRayCut ρ' (x i) 0 (b i)) ⊔ pow σ (baseKernel ρ')) (pow σ (baseKernel ρ')) =
      ρ.M.rel ((span2 v fun i => cutSubspace ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.topPath, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.topPath, 0⟩)) := by
  let val : Tag {y // IsAdmissible I y} →o Tag (PartitionPath BinaryIndex) := tagOrderMap Subtype.val
  let ρ₀ := ρ.pull val val
  let ρ₁ := ρ'.pull (tagOrderMap fun y : {y // IsAdmissible I y} => A.pc y) (tagOrderMap fun y : {y // IsAdmissible I y} => A.pr y)
  let k₀ : Tag {y // IsAdmissible I y} := ⟨⟨PartitionPath.topPath, adapted_chain_top_path I⟩, 0⟩
  have steps := corresponding_sigmaMatrices_sup v fun i => ρ₀.ray_cuts_correspond ρ₁ k₀ (fun y =>
      ⟨shift3 (x i) y, (hx i).shift3 y⟩) 0 (b i)
  have := RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure (c := 1) (fun b a m =>
      (A.agree (val ∘ b) (val ∘ a) m (fun k => (b k).c.2)
    fun i => (a i).c.2).trans (one_mul _).symm) steps (corresponding_pow_kernel k₀)
  rw [ENNReal.coe_one, one_mul] at this
  exact this

theorem dim_filtration_span_eq_rayCutRank {ρ : RankRealization r} (m : StepRealization ρ) (ρ' : RankRealization A.r)
    (v : Matrix σ ι ℤ) {x : ι → PartitionPath BinaryIndex}
    (hx : ∀ i, IsAdmissible I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    FiniteRankModel.size2 (columnSpan v fun i => (m.F (x i)).step (β - β₀ i)) = rayCutRank ρ' (v.map (↑)) x β₀ β := by
  have up : ∀ i, cutSubspace ρ (x i) 0 (β - β₀ i) ≤ ρ.U ⟨PartitionPath.topPath, 0⟩ ⊔ ρ.K ⟨PartitionPath.topPath, 0⟩ := fun i => by
    simpa only [scaled_path_zero] using rayCut_le_sup_at_zero ρ ⟨PartitionPath.topPath, 0⟩ (shift3 (x i)) 0 (β - β₀ i)
  rw [rayCutRank, tensorPowBinomTerm, rel_rayCut_eq_across_realizations ρ ρ' _ hx,
      ← dim_columnSpan_eq_rel m.W le_sup_right v (fun i => le_ray_cut ρ _ _ _ _) up]
  simp only [fun i => m.step (x i) (hx i).1]

end AuxiliaryTheory.PlanarValuation.PartitionRankIntegral
