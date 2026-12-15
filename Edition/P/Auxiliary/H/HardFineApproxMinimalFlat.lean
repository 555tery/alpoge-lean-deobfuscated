/- Reading edition
Uses the four-point violation implied by hardness of fine approximation to obtain a flat
realization and hence minimal flat Liouville data.
-/

module

public import P.Auxiliary.A.AdmissibleFlatsDiscretization
public import P.Auxiliary.F.FourPointObstructionApproximation
public import P.Auxiliary.F.FlatValuationHalfSupportFormula

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

theorem hardFineApprox.minimalFlatData_nonempty (h : hardFineApprox) : Nonempty MinimalFlatLiouvilleData :=
  RealizableByFlat.minimalFlatData_nonempty h.violation_of_hardFineApprox.importedPlaneHeightTheorem

end AuxiliaryTheory
