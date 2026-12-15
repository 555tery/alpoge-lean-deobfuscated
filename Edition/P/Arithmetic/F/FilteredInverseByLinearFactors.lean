/- Reading edition
Constructs a polynomial inverse modulo a product of linear factors from inverses at their
roots, bounding its filtration level by r times the combined input weights.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

theorem filtered_inverse_of_pointwise_units : polyLawsImplyFilteredInverse := by
  intro hComparison3 hRestriction3 k A _ _ _ F α s b ν Q r e e' hr hQ hν hRoot5
  obtain ⟨hmono, -, hmul⟩ := hComparison3 k A F
  have hC := (hRestriction3 k A F).2.1
  classical
  have key : ∀ t : Finset α, (∀ i ∈ t, ν i ∈ F.level e') → (∀ i ∈ t, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ polynomialLevel F (t.card * (e + e')), (∏ i ∈ t, (X - C (b i))) ∣ 1 - V * Q := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ => ⟨0, zero_mem _, by simp⟩
    | insert i t hi ih =>
      intro hν hRoot5
      obtain ⟨V, hV, hdvd⟩ := ih (fun j hj => hν j (Finset.mem_insert_of_mem hj))
        (fun j hj => hRoot5 j (Finset.mem_insert_of_mem hj))
      have hNuAux3 := hC _ _ (hν i (Finset.mem_insert_self i t))
      refine ⟨V + C (ν i) - V * C (ν i) * Q, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        refine sub_mem (add_mem (hmono (by nlinarith) hV) (hmono (by nlinarith) hNuAux3)) ?_
        exact hmono (le_of_eq (by ring)) (hmul _ _ _ _ (hmul _ _ _ _ hV hNuAux3) hQ)
      · have hLin2 : X - C (b i) ∣ 1 - C (ν i) * Q := by
          rw [dvd_iff_isRoot]
          simp [hRoot5 i (Finset.mem_insert_self i t)]
        rw [Finset.prod_insert hi,
          show 1 - (V + C (ν i) - V * C (ν i) * Q) * Q = (1 - C (ν i) * Q) * (1 - V * Q) by ring]
        exact mul_dvd_mul hLin2 hdvd
  obtain ⟨V, hV, hdvd⟩ := key s hν hRoot5
  exact ⟨V, hmono (Nat.mul_le_mul_right _ hr) hV, hdvd⟩

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
