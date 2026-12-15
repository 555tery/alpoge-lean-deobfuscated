/- Reading edition
Proves that a block polynomial matrix with g columns of total degree at most one and
remaining columns constant has determinant of total degree at most g, via the Leibniz
expansion.
-/

module
public import P.AbelianHeights.A.AlgebraicInputStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

theorem det_total_degree_le_of_linear_block : DetDegreeBound := by
  intro R σ _ g r M hl hr
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun τ _ => ?_
  rw [← map_intCast (C : R →+* MvPolynomial σ R), Fintype.prod_sum_type]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  calc _ ≤ ∑ _a : Fin g, 1 + ∑ _b : Fin r, 0 :=
        (totalDegree_mul _ _).trans <| add_le_add
          ((totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun a _ => hl _ a)
          ((totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun b _ => (hr _ b).le)
    _ = g := by simp

end ArithmeticCore.AbelianHeights2.SlotRelation
