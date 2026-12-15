/- Reading edition
Shows distinct naturals cannot both be congruent to an element modulo the maximal ideal,
then chooses a natural shift c making each z − c a unit or controlling its inverse.
-/

import P.Arithmetic.L.LogDerivativeUnitSublattice

open KaehlerDifferential

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.DecompositionLogDescent

variable {k E : Type} [Field k] [Field E] [Algebra k E]

variable [CharZero k]

private theorem nat_eq_of_valuation_sub_lt_one (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O) {z : E}
    {a b : ℕ} (ha : O.valuation (z - a) < 1) (hb : O.valuation (z - b) < 1) : a = b := by
  have key : ∀ a b : ℕ, a < b → O.valuation (z - a) < 1 → O.valuation (z - b) < 1 → False := by
    intro a b hab ha hb
    have e : ((b - a : ℕ) : E) = (z - a) - (z - b) := by
      rw [Nat.cast_sub hab.le]; ring
    have h1 : O.valuation ((b - a : ℕ) : E) < 1 := by
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)
    rw [valuation_nat_cast_eq_one_of_ne_zero2 hk (Nat.sub_ne_zero_of_lt hab)] at h1
    exact lt_irrefl _ h1
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b h ha hb).elim
  · exact h
  · exact (key b a h hb ha).elim
theorem exists_shift_weighted_dist_le (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O) (S : Finset E) :
    ∃ c : ℕ, ∀ z ∈ S, (O.valuation z ≤ 1 → O.valuation (z - c) = 1) ∧ O.valuation (z - c)⁻¹ ≤ 1 ∧
      O.valuation (z * (z - c)⁻¹) ≤ 1 ∧ (1 < O.valuation z → O.valuation (z - c)⁻¹ < 1) := by
  set B : Set ℕ := ⋃ z ∈ (S : Set E), {c : ℕ | O.valuation (z - c) < 1}
  have hfin : B.Finite := by
    refine Set.Finite.biUnion S.finite_toSet fun z _ => ?_
    exact Set.Subsingleton.finite fun a ha b hb => nat_eq_of_valuation_sub_lt_one O hk ha hb
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  refine ⟨c, fun z hz => ?_⟩
  have hnot : ¬ O.valuation (z - c) < 1 := fun h => hc (Set.mem_biUnion (x := z) hz h)
  have hControl4 : 1 ≤ O.valuation (z - c) := not_lt.1 hnot
  have hc1 : O.valuation (c : E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O c)
  have hNonzero : z - c ≠ 0 := by
    intro h; rw [h, map_zero] at hControl4; exact not_le.2 zero_lt_one hControl4
  have hpos : 0 < O.valuation (z - c) := lt_of_lt_of_le zero_lt_one hControl4
  have hinv : O.valuation (z - c)⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hControl4
  by_cases hValLe22 : O.valuation z ≤ 1
  · have heq : O.valuation (z - c) = 1 := le_antisymm (Valuation.map_sub_le _ hValLe22 hc1) hControl4
    refine ⟨fun _ => heq, hinv, ?_, fun h => absurd h (not_lt.2 hValLe22)⟩
    rw [map_mul, map_inv₀, heq, inv_one, mul_one]; exact hValLe22
  · have hlt : 1 < O.valuation z := not_le.1 hValLe22
    have heq : O.valuation (z - c) = O.valuation z :=
      Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hc1 hlt)
    have hZero : O.valuation z ≠ 0 := ne_of_gt (lt_trans zero_lt_one hlt)
    refine ⟨fun h => absurd h hValLe22, hinv, ?_, fun _ => ?_⟩
    · rw [map_mul, map_inv₀, heq, mul_inv_cancel₀ hZero]
    · rw [map_inv₀, heq]; exact inv_lt_one_of_one_lt₀ hlt

end ArithmeticCore.ImportedLogarithmicSpecialAck.DecompositionLogDescent
