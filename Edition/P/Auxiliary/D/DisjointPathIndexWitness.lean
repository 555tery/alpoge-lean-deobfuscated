/- Reading edition
Obtains a witness associated with two disjoint finite index sets under positive
homogeneity and the stated hypotheses on the partition-path matrix functional.
-/

module

public import P.Auxiliary.G.GaussianThresholdPairingEstimates
public import P.Auxiliary.A.AugmentedMatrixDefectScaling
import P.Auxiliary.D.DisjointPartitionPathProductLimits

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem nonempty_disjoint_index_witness {F : Flat} (hF : F.PositivelyHomogeneous) {r : TaggedMatrixRank
    (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : IsLimitRelation F r) (h0 : PartitionFiltrationModel r)
    {I I' : Finset BinaryIndex} (hd : Disjoint I I') : Nonempty (ProductExtension r I I') := by
  obtain ⟨F', hF', hm⟩ := exists_homogeneous_reflection F hF
  exact PartitionPathLevels.ComparisonData.nonempty_disjoint_index_witness ⟨hm, hF, hF', h, h0⟩ hd

end AuxiliaryTheory.PlanarValuation
