/- Reading edition
Combines the action obtained from a representation with normality, chain, scaling,
addition, lifting and power properties to construct an equivariant model over ℚ.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditions
public import P.Auxiliary.E.EquivariantFiltrationModelErgodicity
import P.Auxiliary.G.GaussianQuadrantCovarianceIdentities

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Full2
variable (Z : Full2)

theorem chain_of_normal : GaussianStepIntersections PartitionPath.IsAdapted2 Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := Filtration2.norm_gram_of_gaussianQuadrant (L := Z.M.Sub Unit) h
  have norm : ∀ {y : PartitionPath CoordSlot}, y.Adapted2 I → norm2 (Z.F y) ^ 2 = PartitionPath.quantileInner I y y := fun hy => by
    rw [(Z.rep.state_comparison_of_same_subset finite_support_chain_closure Z.model ⟨I, hy⟩).2, hy.norm_sq_eq_pairing]
  rw [pairing2, Z.rep.dist_eq_quantileDist finite_support_chain_closure Z.model hx hx' hc,
      PartitionPath.dist_sq_eq_pairings hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact gaussianQuadrant_congr_cov (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
theorem power2 {m : ℕ} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ) (h : ∀ i j, (x i j).Adapted2 (c.I j)) :
    FiniteRankModel.size2 (M := Z.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      FiniteRankModel.size2 (M := Z.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i)
        ((Z.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))) := by
  let X : Option κ → Fin m → PartitionPath CoordSlot := fun o => o.elim (fun _ => .topPath) x
  have on : ∀ o j, (X o j).Adapted2 (c.I j) := fun o j => by
    cases o
    exacts [PartitionPath.supported_zero, h _ j]
  rw [← FiniteRankModel.combine_eq_iSup, ← FiniteRankModel.combine_eq_iSup]
  refine Z.rep.dim_eq_of_functional_eq finite_support_chain_closure Z.model (fun o => PartitionPath.listSum2 (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.finite_support_pow_and_list_sum (on o)).2) (fun o => (c.finite_support_pow_and_list_sum (on o)).1)
    ⟨none, c.pow_and_list_sum_zero.2, c.pow_and_list_sum_zero.1⟩ (fun o => ?_)
    (fun w s β hw => Z.hPowMem2 c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.finite_support_pow_and_list_sum (on o)).2.norm_eq_zero_iff2, ← (c.finite_support_pow_and_list_sum
      (on o)).1.norm_eq_zero_iff2, c.norm_pow_eq_norm_list_sum (on o)]

def toEquivariantModel2 : EquivariantModel ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.exists_lifted_group_action finite_support_chain_closure Z.model Z.gen).choose
  hActDim := (Z.rep.exists_lifted_group_action finite_support_chain_closure Z.model Z.gen).choose_spec.1
  act_filtration_step g x a h := (Z.rep.exists_lifted_group_action finite_support_chain_closure Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.chain_of_normal
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.scale_eq_smul finite_support_chain_closure Z.model hx hξ
  add := Z.add
  lift := Z.lift
  dist_lift := Z.dist_lift
  power := Z.power2

end Full2

end AuxiliaryTheory
