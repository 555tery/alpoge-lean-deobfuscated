/- Reading edition
Applies a general existence result to obtain a witness for the associated structure of a
matrix functional on two preordered types.
-/

module

public import P.Auxiliary.T.TaggedMatrixRanksAndRealizations
import P.Auxiliary.O.OrderedRankRealizationByPresentations
import P.Auxiliary.R.RankRealizationFromFiniteRestrictions

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem OrderedMatrixRank.nonempty_associated_structure {C R : Type} [Preorder C] [Preorder R] (r :
    OrderedMatrixRank C R) : Nonempty (RankRealization r) :=
  OrderedRankRealization.realization_of_finite_restrictions r fun _ _ => OrderedRankRealization.nonempty_rank_realization _

end AuxiliaryTheory.PlanarValuation
