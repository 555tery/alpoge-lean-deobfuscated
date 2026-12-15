/- Reading edition
Shows that binary pullbacks preserve adaptation, addition, and comparability, proves
convergence of quantile inner products, and approximates renamings by local binary
permutations.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportC
public import P.Auxiliary.D.DyadicApproximationOfConfigurations
import P.Auxiliary.B.BinaryPullbacksOfPartitionPaths

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace PartitionPath
variable {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (k : ℕ)
set_option linter.unusedVariables false in
theorem pull_chain_and_adapted (hx : x.ImportedChain) (h : x.Adapted2 I) : (x.pull k).ImportedChain ∧
    (x.pull k).Adapted2 (CoordSlot.bitIndices k I) :=
  DyadicApproximation.pull_chain_and_adapted k h
theorem disjoint_binary_index_sets (h : Disjoint I I') (k' : ℕ) : Disjoint (CoordSlot.bitIndices k I) (CoordSlot.bitIndices k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := DyadicApproximation.mem_bitIndices.1 hb
  obtain ⟨n', hn', j', -, e⟩ := DyadicApproximation.mem_bitIndices.1 hb'
  exact Finset.disjoint_left.1 h hn ((DyadicApproximation.bitIndex_injective e).1 ▸ hn')
theorem pull_add (x x' : PartitionPath CoordSlot) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
set_option linter.unusedVariables false in
theorem comparable_pull (hx : x.ImportedChain) (hx' : x'.ImportedChain) (h : Comparable3 I x x') :
    Comparable3 (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := DyadicApproximation.pull_chain_and_adapted k h.1
  obtain ⟨c', hApprox⟩ := DyadicApproximation.pull_chain_and_adapted k h.2.1
  refine ⟨on, hApprox, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [DyadicApproximation.join_at_of_nonpos c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [DyadicApproximation.join_at_of_nonpos c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [DyadicApproximation.join_at_of_pos h.1 hs, DyadicApproximation.join_at_of_pos h.2.1 ht] at this
  rw [DyadicApproximation.join_at_of_pos on hs, DyadicApproximation.join_at_of_pos hApprox ht, pull, pull,
      ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => DyadicApproximation.comap_mono2 _ le) fun le => DyadicApproximation.comap_mono2 _ le
theorem tendsto_quantileInner_pull (hx : x.ImportedChain) (hx' : x'.ImportedChain) (h : Comparable3 I x x') :
    Tendsto (fun k => quantileInner (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k)) atTop (𝓝 (quantileInner I x x')) :=
  DyadicApproximation.tendsto_quantileInner_pull hx hx' h.1 h.2.1
end PartitionPath

theorem PointModel.cauchySeq_map_pull (m : PointModel BinaryIndex) {x : PartitionPath CoordSlot} (hx : x.ImportedChain) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := DyadicApproximation.dist_pullback_small_of_mismatch m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, SizedIndex.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := DyadicApproximation.bitIndices_mono le (subset_refl I)
  rw [dist_comm]
  exact (close (CoordSlot.bitIndices k' I) _ _ (DyadicApproximation.agreeOn_le_comap_approx sub)
      (DyadicApproximation.agreeOn_le_comap_approx subset_rfl)
    ((DyadicApproximation.prob_not_agreeOn_le le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem PointModel.exists_localRenaming_pull_tendsto (m : PointModel BinaryIndex) {I : Finset CoordSlot} {g :
    Equiv.Perm (Config CoordSlot)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (Config BinaryIndex), (∀ k, IsLocalRenaming (h k)) ∧
      ∀ x : PartitionPath CoordSlot, x.ImportedChain → x.Adapted2 I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, hDyadicApprox, lim⟩ := DyadicApproximation.exists_binary_renamings_approx hg
  refine ⟨h, fun k => ⟨_, hDyadicApprox k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := DyadicApproximation.dist_pullback_small_of_mismatch m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := DyadicApproximation.agreeOn_le_comap_approx (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, DyadicApproximation.pull_eq_approx k x, DyadicApproximation.move_pullback_path]
  exact (close (CoordSlot.bitIndices k I) (g.symm ∘ CoordSlot.approx k) _ (fun _ _ e => hg.inv2.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((hDyadicApprox k).inv2.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end AuxiliaryTheory
