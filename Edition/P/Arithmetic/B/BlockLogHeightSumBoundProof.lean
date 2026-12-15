/- Reading edition
Derives a bound on the summed block log heights over coordinates outside a finite set from
the height splitting result, counting left coordinates and the q+1 remaining right
coordinates.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart2

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open NumberField Height HeightFunctions

theorem block_log_height_sum_bound : BlockSplitImpliesSumBound := by
  intro hB κ τ F _ _ _ _ _ _ c z D q e
  obtain ⟨hc, hz, -⟩ := hB κ τ F c z ∅
  classical
  have hsum : ∑ s : {s // s ∉ D}, blockLogHeight Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) =
      ∑ s, if s ∉ D then blockLogHeight Sum.isLeft (Sum.elim c z) (Sum.isLeft s) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun s => s ∉ D) (fun _ => by simp)
      fun s => blockLogHeight Sum.isLeft (Sum.elim c z) (Sum.isLeft s)).symm
  rw [hsum, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, hc, hz]
  gcongr
  · calc ∑ k : κ, (if Sum.inl k ∉ D then logHeight c else 0) ≤ ∑ _k : κ, logHeight c :=
          Finset.sum_le_sum fun k _ => by split_ifs <;> simp [logHeight_nonneg]
      _ = Fintype.card κ * logHeight c := by simp
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Fintype.card_congr e,
      Fintype.card_fin]
    push_cast
    rfl

end ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
