/- Reading edition
Uses induction on the list of linear factors and the reciprocal product formula to express
polynomial quotient residues as divided differences.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

private lemma aeval_linear_factor_product {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (L : List k) : aeval x (linearFactorProduct L) = (L.map fun b => x - algebraMap k K b).prod := by
  simp [linearFactorProduct, map_list_prod, Function.comp_def]

theorem divided_diff_of_inverse_residue : inverseResidueImpliesDividedDiff := by
  intro hconst k K _ _ _ R x B hR L G hL
  induction L generalizing G with
  | nil => simpa [linearFactorProduct, dividedDifference] using hR.reg G 1 (by simp)
  | cons b L ih =>
    have hxb : x - algebraMap k K b ≠ 0 :=
      sub_ne_zero.2 fun h => hR.transcendental (h ▸ isAlgebraic_algebraMap b)
    have hG : aeval x G = (x - algebraMap k K b) * aeval x (G /ₘ (X - C b)) +
        algebraMap k K (G.eval b) := by
      conv_lhs => rw [← modByMonic_add_div G (X - C b), modByMonic_X_sub_C_eq_C_eval]
      simp [add_comm]
    have hsplit : aeval x G / aeval x (linearFactorProduct (b :: L)) =
        aeval x (G /ₘ (X - C b)) / aeval x (linearFactorProduct L) +
          G.eval b • (aeval x (linearFactorProduct (b :: L)))⁻¹ := by
      rw [hG, add_div, Algebra.smul_def, ← div_eq_mul_inv, aeval_linear_factor_product, aeval_linear_factor_product,
        List.map_cons, List.prod_cons, mul_div_mul_left _ _ hxb]
    have hBase4 := hconst k K R x B hR (b :: L) (List.cons_ne_nil _ _) hL
    rw [hsplit, map_add, map_smul, ih _ fun c hc => hL c (List.mem_cons_of_mem b hc),
      aeval_linear_factor_product, hBase4]
    cases L with
    | nil => simp [dividedDifference]
    | cons c L => simp [dividedDifference]

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
