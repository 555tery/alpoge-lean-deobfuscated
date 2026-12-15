/- Reading edition
Uses the existence of a nonzero witness for each scaled point and finite-dimensional
subfield to establish an off-locus polynomial statement, with its exact content depending
on abstract predicates.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

namespace ArithmeticCore.ValuedFunctionFields

theorem exists_element_of_minimal_positive_order : CofiniteNotComparableStep := by
  intro _ _ hU L Ω _ _ _ t hb N b
  obtain ⟨hpos, ⟨w, hNSetAux, hw⟩, -⟩ := hU L Ω t hb N b
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hw
    simp [size2] at hw
    linarith
  refine ⟨w, hw0, fun b' hb' hs => ?_⟩
  rw [hs w hNSetAux, hb'] at hw
  simp [size2] at hw
  linarith

end ArithmeticCore.ValuedFunctionFields
