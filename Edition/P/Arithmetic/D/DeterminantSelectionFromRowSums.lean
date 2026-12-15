/- Reading edition
Expands a determinant of row sums to select one summand per row with nonzero determinant
and valuation at least that of the original determinant.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core

theorem det_sum_rows_eq_sum_det {L : Type} [Field L] {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : Fin s → ι → Fin s → L) :
    (Matrix.of fun a => ∑ k, u a k).det = ∑ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det :=
  (Matrix.detRowAlternating : (Fin s → L) [⋀^Fin s]→ₗ[L] L).toMultilinearMap.map_sum fun a k => u a k

theorem determinant_row_selection : DeterminantRowSelection := by
  intro L _ _ w s ι _ u hDetAux4
  classical
  have hsum := det_sum_rows_eq_sum_det u
  obtain ⟨hKappa, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hsum]; exact hDetAux4)
  obtain ⟨κ, -, hκ⟩ := Finset.exists_max_image Finset.univ
    (fun κ : Fin s → ι => w.valuation L (Matrix.of fun a => u a (κ a)).det) ⟨hKappa, Finset.mem_univ _⟩
  have hle : w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤
      w.valuation L (Matrix.of fun a => u a (κ a)).det := by
    rw [hsum]
    exact (w.valuation L).map_sum_le fun κ' _ => hκ κ' (Finset.mem_univ _)
  refine ⟨κ, fun h0 => hDetAux4 ?_, hle⟩
  rw [h0, map_zero] at hle
  exact (Valuation.zero_iff _).1 (le_antisymm hle zero_le)

end ArithmeticCore.UniformSelection.PolyNorms
