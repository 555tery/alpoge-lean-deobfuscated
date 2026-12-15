/- Reading edition
Proves bound predicates add over direct sums, defines a rearranged triple sum with
membership, flattening and projection formulas, and propagates bounds through replications
and entropy corrections.
-/

module

public import P.Auxiliary.R.ReplicatedBlockDiagonalBounds

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace MassReindexing
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

theorem hasBound_sum {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.HasConeLowerBound S α s) (hT : A.HasConeLowerBound T α s') :
    A.HasConeLowerBound (blockSum2 S T) α (s + s') := by
  have h1 : flat (blockSum2 S T) = T := sub_ext fun x => by
    rw [mem_flat, mem_blockSum]
    exact and_iff_right S.1.zero_mem
  have h2 : sharp_inequalities_and_all_degrees (blockSum2 S T) = S := sub_ext fun x => by
    simp only [mem_fstProjection, mem_blockSum]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (HasConeLowerBound.of_flat_and_projection (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def rearrangeSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  perm_matrix (Equiv.sumSumSumComm ι κ μ ν) (blockSum2 X (blockSum2 Y Z))

theorem mem_rearrangeSum_iff (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (rearrangeSum X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [rearrangeSum, mem_reindex, mem_blockSum, mem_blockSum]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl

theorem flat_rearrangeSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (rearrangeSum X Y Z) = blockSum2 (flat X) Z :=
  sub_ext fun x => by
    rw [mem_flat, mem_rearrangeSum_iff, mem_blockSum, mem_flat]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)

theorem projection_rearrangeSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    sharp_inequalities_and_all_degrees (rearrangeSum X Y Z) = blockSum2 (sharp_inequalities_and_all_degrees X) Y :=
  sub_ext fun x => by
    simp only [mem_fstProjection, mem_rearrangeSum_iff, mem_blockSum]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩

theorem localDefect_le_rearrangeSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.globalMapDefect (projLeft ι κ) X ≤ A.globalMapDefect (projLeft _ _) (rearrangeSum X Y Z) := by
  rw [rearrangeSum, localDefect_reindex _ (.refl _) (t := Matrix.fromBlocks (projLeft ι κ) 0 0 (projLeft μ ν)), localDefect_fromBlocks]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi : i = k <;> simp [projLeft, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi : i = k <;> simp [projLeft, Equiv.sumSumSumComm, hi]
    all_goals simp [projLeft]

theorem hasBound_sum_triple {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.Generated X) (hY : A.Generated Y)
    (hDataZ : A.Generated Z) (hopen : A.HasConeLowerBound (blockSum2 (flat X) Z) α s') (hConeLowerBound :
        A.HasConeLowerBound (blockSum2 (sharp_inequalities_and_all_degrees X) Y) α s) :
    A.HasConeLowerBound (blockSum2 X (blockSum2 Y Z)) α (s + s' + A.tau2 (projLeft ι κ) X) := by
  rw [← flat_rearrangeSum X Y Z] at hopen
  rw [← projection_rearrangeSum X Y Z] at hConeLowerBound
  have hw : A.Generated (rearrangeSum X Y Z) := generated_map _ (generated_direct_sum hX (generated_direct_sum hY hDataZ))
  refine (EquivariantBasisChanges.symm ⟨_, rfl⟩).has_bound ((hopen.of_flat_and_projection hConeLowerBound).mono ?_)
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ hX)]
  gcongr
  · exact matrix_cost_ne_top_of_generated _ hw
  · exact localDefect_le_rearrangeSum X Y Z

theorem hasBound_projection_replicate {X : A.M.Sub (ι ⊕ κ)} (hX : A.Generated X) (hmid : A.HasConeLowerBound
    (blockSum2 (flat X) (sharp_inequalities_and_all_degrees X)) α s)
    (q : ℕ) :
    A.HasConeLowerBound (blockSum2 (sharp_inequalities_and_all_degrees X) (replicate2 q X)) α (α *
        FiniteRankModel.size2 (sharp_inequalities_and_all_degrees X) + q * (s + A.tau2 (projLeft ι κ) X)) := by
  induction q with
  | zero => simpa using (blockSum_empty_right_reindex _ (replicate2 0 X)).symm.has_bound (HasConeLowerBound.self2
      (sharp_inequalities_and_all_degrees X) α)
  | succ q ih =>
    have h := hasBound_sum_triple hX (generated_replicate q hX) (generated_map _ hX) hmid ih
    have e : EquivariantBasisChanges (blockSum2 X (blockSum2 (replicate2 q X) (sharp_inequalities_and_all_degrees X)))
        (blockSum2 (sharp_inequalities_and_all_degrees X) (replicate2 (q + 1) X)) :=
      (blockSum_assoc_reindex _ _ _).symm.trans (((blockSum_copies_reindex_succ q X).blockSum2 (.refl2 _)).trans
          (blockSum_comm_reindex _ _))
    refine (e.has_bound h).mono (le_of_eq ?_)
    push_cast
    ring

theorem hasBound_replicate_succ {X : A.M.Sub (ι ⊕ κ)} (hX : A.Generated X) (hmid : A.HasConeLowerBound (blockSum2 (flat X)
    (sharp_inequalities_and_all_degrees X)) α s)
    (q : ℕ) : A.HasConeLowerBound (replicate2 (q + 1) X) α (α * FiniteRankModel.size2 X + q * s + (q + 1) * A.tau2 (projLeft ι κ) X) := by
  have h := hasBound_sum_triple hX (generated_replicate q hX) (generated_bot (ι := Empty))
    ((blockSum_empty_right_reindex _ _).symm.has_bound (HasConeLowerBound.self2 (flat X) α)) (hasBound_projection_replicate hX hmid q)
  have e : EquivariantBasisChanges (blockSum2 X (blockSum2 (replicate2 q X) (⊥ : A.M.Sub Empty))) (replicate2 (q + 1) X) :=
    ((EquivariantBasisChanges.refl2 X).blockSum2 (blockSum_empty_right_reindex _ _)).trans (blockSum_copies_reindex_succ q X)
  refine (e.has_bound h).mono (le_of_eq ?_)
  rw [← mass_flat_add_mass_complement X]
  ring

theorem hasBound_sub_binEntropy {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.basicSubs) (hc : EquivariantBasisChanges (blockSum2
        (blockSum2 I K) (LocalModels.productSub U)) (blockSum2 S T))
    (hl : FiniteRankModel.size2 K + FiniteRankModel.size2 I = FiniteRankModel.size2 S) (n : ℕ) (h :
        A.HasConeLowerBound (replicate2 n S) α s) :
    A.HasConeLowerBound (blockSum2 (replicate2 n K) (replicate2 n I)) α (s - n * ∑ j, Real.binEntropy (FiniteRankModel.size2 (U j))) := by
  have hT : FiniteRankModel.size2 T = ∑ j, FiniteRankModel.size2 (U j) := by
    have := hc.mass_eq
    simp only [FiniteRankModel.dim_sum, rank_sigmaTensor] at this
    linarith
  have e : EquivariantBasisChanges (blockSum2 (replicate2 n S) (replicate2 n T))
      (blockSum2 (blockSum2 (replicate2 n K) (replicate2 n I)) (LocalModels.productSub fun p : μ × Fin n => U p.1)) := by
    rw [← copies_sigmaTensor]
    exact (copies_blockSum_reindex n S T).symm.trans <| (hc.symm.replicate2 n).trans <|
      (copies_blockSum_reindex n (blockSum2 I K) (LocalModels.productSub U)).trans <|
        ((copies_blockSum_reindex n I K).trans (blockSum_comm_reindex _ _)).blockSum2 (.refl2 _)
  have h' := HasConeLowerBound.remove_basic_tensor (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1)
    (e.has_bound (hasBound_sum h (HasConeLowerBound.self2 (replicate2 n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [weightedEntropyBound, mass_copies, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end MassReindexing
end ArithmeticModel
end AuxiliaryTheory
