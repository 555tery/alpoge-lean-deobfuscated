/- Reading edition
Shows an anisotropic traceless 2×2 matrix over ZMod p has nonzero determinant and
lower-left entry, and derives quadratic character sum nonvanishing from an SL2-indexed sum
nonvanishing statement.
-/

module
public import P.Arithmetic.C.CartanAndIsotropicStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix

theorem det_ne_zero_and_lower_entry_ne_zero {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hIndexJ : IsAnisotropicTraceless J) : J.det ≠ 0 ∧ J 1 0 ≠ 0 := by
  refine ⟨by simpa using hIndexJ.2 0, fun h0 => hIndexJ.2 (J 0 0) ?_⟩
  have hEleven : J 1 1 = -J 0 0 := by
    have h := hIndexJ.1
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  rw [Matrix.det_fin_two, h0, hEleven]
  ring

theorem quadratic_sum_nonvanishing_of_sl2_sums (h : ExistsNonvanishingPhaseSum) : QuadraticCharacterSumNonvanishing := by
  intro p _ K _ ψ J s V Z ν c hψ hp hIndexJ hs hNonzero hg hV hZ6 hν hVNorm hDataZ hc
  obtain ⟨hDetAux4, hAux2⟩ := det_ne_zero_and_lower_entry_ne_zero hIndexJ
  exact h p K ψ J s V Z ν c hψ hp hIndexJ.1 hDetAux4 hAux2 hs hNonzero hg hV hZ6 hν hVNorm hDataZ hc

end ArithmeticCore.ExtendedVars.RationalPlaces
