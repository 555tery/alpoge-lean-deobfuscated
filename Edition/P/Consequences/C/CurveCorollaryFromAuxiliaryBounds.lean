/- Reading edition
Combines auxiliary bounds, linear system height estimates, growth closure and a lifting
hypothesis to derive a further conditional result for curves.
-/

module
public import P.Consequences.L.LocalAuxiliaryFunctionBoundStatements

@[expose] public section

namespace ArithmeticResults.Curves2
open ArithmeticCore.V.Vojta

theorem curve_corollary_of_auxiliary_bounds : LocalAuxiliaryBoundsReduction := by
  intro hRatCase hWr hOfRatWronskian hAuxiliaryBound hIndepAux12 hModularBound hModAux2 hBase34 hModular hSelect
      hSpan4 G G' hLift2 hComparison2
  have hG : Good G := hLift2.1
  have hGCube : Good G^[3] := (hModular G hG).2.1 2
  have hMod := hModularBound hModular (hOfRatWronskian hRatCase hWr) hAuxiliaryBound G^[3] hGCube (hIndepAux12 hModular G hG)
  rw [← Function.iterate_mul] at hMod
  exact hBase34 hModular hSelect hSpan4 G G' hLift2 hComparison2 hMod (hModAux2 hModular hSelect G hG)

end ArithmeticResults.Curves2
