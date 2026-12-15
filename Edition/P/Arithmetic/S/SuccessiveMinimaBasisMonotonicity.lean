/- Reading edition
Proves that the measured sizes of successive columns of a matrix satisfying the minima
conditions form a nondecreasing sequence.
-/

import P.Arithmetic.S.SuccessiveMinimaOverNumberFields

noncomputable section
namespace ArithmeticCore.FixedDegree2

theorem minima_basis_sizes_monotone : minimaMonotoneStatement := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨hCLinIndep, hCSpec⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero hCLinIndep
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (hCSpec k).2 _ (hCSpec k').1 (hind.notMem_span_image hout)

end ArithmeticCore.FixedDegree2
