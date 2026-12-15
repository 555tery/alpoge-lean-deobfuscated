/- Reading edition
Proves linearly independent functions on a finite set into a field admit evaluation points
making the associated square matrix of values have nonzero determinant.
-/

module
public import P.AbelianHeights.A.AlgebraicInputStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

theorem exists_nonzero_det_of_linearIndependent : IndependentMinorExistence := by
  intro S κ L _ _ _ _ v hWitness
  set A : Matrix L κ S := Matrix.of fun l j => v j l
  have hcol : LinearIndependent S A.col := hWitness
  have hSpanTop : Submodule.span S (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol, Module.finrank_fintype_fun_eq_card]
  obtain ⟨ι, a, ha, homogeneous_eq_span_variable_pow, hli⟩ := exists_linearIndependent' S A.row
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  let b : Module.Basis ι S (κ → S) := Module.Basis.mk hli (by rw [homogeneous_eq_span_variable_pow, hSpanTop])
  let e : κ ≃ ι := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_fintype_fun_eq_card (R := S), Module.finrank_eq_card_basis b]
  refine ⟨a ∘ e, (Matrix.isUnit_iff_isUnit_det _).mp ?_ |>.ne_zero⟩
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective)

end ArithmeticCore.AbelianHeights2.SlotRelation
