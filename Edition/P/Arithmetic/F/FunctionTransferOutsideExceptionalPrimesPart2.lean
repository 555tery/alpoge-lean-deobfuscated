/- Reading edition
Derives a transfer statement for a function satisfying the given hypotheses while
preserving the exceptional set of primes from the original estimate.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2

namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.FunctionTransfer
open ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem function_transfer : FunctionTransfer := by
  intro A d n S σ _ _ Z w y e p m f hf hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hPE E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP hPE E hE)

theorem function_transfer_of_combined_laws : FunctionTransferReduction := fun _ _ => function_transfer

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.FunctionTransfer
