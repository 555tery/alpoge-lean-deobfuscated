/- Reading edition
Applies an existing bound with the supplied hypothesis and parameter to establish the
required property of the specified object.
-/

module

public import P.Auxiliary.P.PartitionPathLimitGeometry
import P.Auxiliary.D.DisjointDimensionProduct

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace PointModel
variable {m : PointModel CoordSlot} {J : Functional CoordSlot} {Δ : ℕ → Functional CoordSlot} (hIndexJ :
    m.tendstoFunctional J) (h : importedIsModel PartitionPath.IsAdapted2 J Δ)
  {M : FiniteRankModel.{0} ℚ} {F : PartitionPath CoordSlot → M.F} (r : DegreeCompatible PartitionPath.IsAdapted2 J M F)
include hIndexJ h r
theorem tendstoFunctional.abelianProd : DisjointDimensionProduct PartitionPath.IsAdapted2 F := hIndexJ.disjointDimensionProduct h r
end PointModel

end AuxiliaryTheory
