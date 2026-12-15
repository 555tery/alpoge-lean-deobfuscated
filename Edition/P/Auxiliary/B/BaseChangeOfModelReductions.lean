/- Reading edition
Shows integer matrices commute with field extension, base change preserves relative values
and equivariance, and hence a model reduction over one field transfers to an extension
field.
-/

module

public import P.Auxiliary.F.FrobeniusPointReductionData
import P.Auxiliary.E.EquivariantModelTransport

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem intMatrix_map_algebraMap {ι κ : Type} (t : Matrix κ ι ℤ) : (intMatrixCast K t).map (algebraMap K K') =
    intMatrixCast K' t := by
  ext k i
  simp

namespace FiniteRankModel.BaseChange
variable {M : FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange M N) {ι : Type} [Fintype ι]

private def appOrderHom (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem rel_baseChange (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [rel_eq_ofReal, ValuedLattice.rel, val_eq_dim, ← InfHomClass.map_inf, B.hDimPreserved]
end FiniteRankModel.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem EquivariantModel.equivariant_baseChange (A : EquivariantModel K) {N : FiniteRankModel.{0} K'}
    (B : FiniteRankModel.BaseChange A.M N)
    {b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ModelTransportData N (B.appOrderHom Unit) b where
  size2 := B.hDimPreserved Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hDimPreserved Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem FrobeniusPointReduction.reduction_baseChange {A : EquivariantModel ℚ} {T : Closed2} {b :
    PlaceEmbedding A.M T} (r : FrobeniusPointReduction A b K) :
    Nonempty (FrobeniusPointReduction A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_algebraic_base_change (K' := K')
  obtain ⟨a, ha⟩ := B.exists_lifted_group_action ⟨r.res.act, r.res.hActDim⟩
  refine ⟨{ res := (r.res.equivariant_baseChange B fun g => ha g Unit).transportModel
            red := (B.appOrderHom _).comp r.red
            dim_red S := (B.hDimPreserved _ _).trans (r.dim_red S)
            redStep x c hx := congrArg (B.app Unit) (r.redStep x c hx)
            map_renaming_eq_action g ι _ S := (congrArg (B.app ι) (r.map_renaming_eq_action g ι S)).trans (ha g ι _).symm
            red_add S S' := (congrArg (B.app _) (r.red_add S S')).trans (B.app_prod _ _)
            red_shift_bounds t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.red_shift_bounds t S
  have e := B.mapComm (intMatrixCast K t) (r.red S)
  rw [intMatrix_map_algebraMap] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.rel_baseChange _ _).trans_le rel)⟩

end AuxiliaryTheory
