/- Reading edition
Proves that divided differences at level one points preserve polynomial filtration bounds
and commute with ring homomorphisms by recursion on the point list.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

theorem divided_diff_laws_of_polynomial_ops : polyOpsImplyDividedDifferenceLaws := by
  intro hb
  refine ⟨fun k A _ _ _ F L G n hL hG => ?_, fun A A' _ _ f L G => ?_⟩
  · induction L generalizing G with
    | nil => exact zero_mem _
    | cons b L ih =>
      have hb₁ : b ∈ F.level 1 := hL b List.mem_cons_self
      cases L with
      | nil => exact (hb k A F).2.2.2.1 n b G hb₁ hG
      | cons c L =>
        rw [dividedDifference]
        exact ih _ (fun d hd => hL d (List.mem_cons_of_mem b hd))
          ((hb k A F).2.2.2.2 n b G hb₁ hG)
  · induction L generalizing G with
    | nil => simp [dividedDifference]
    | cons b L ih =>
      cases L with
      | nil => simp [dividedDifference, eval_map, eval₂_at_apply]
      | cons c L =>
        rw [dividedDifference, ih]
        simp only [List.map_cons, dividedDifference, map_divByMonic f (monic_X_sub_C b),
          Polynomial.map_sub, map_X, map_C]

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
