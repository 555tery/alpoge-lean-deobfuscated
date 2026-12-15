/- Reading edition
Computes the exact number of section input indices and bounds it by (|φ| + 1)(s + r + 2)³
using two cubic estimates.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

namespace ArithmeticCore.FixedDegree2
open Fintype (card)
open Indices2 (SectionInputIndex)

namespace SectionInputCardBound

theorem card_section_input_index (s r : ℕ) (φ : Type) [Fintype φ] :
    card (SectionInputIndex s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [SectionInputIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem succ_mul_sq_add_self_le_cube {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem add_mul_add_three_le_cube {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end SectionInputCardBound

theorem section_input_card_bound : SectionInputCardBound := by
  intro s r φ _
  rw [SectionInputCardBound.card_section_input_index]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := SectionInputCardBound.succ_mul_sq_add_self_le_cube (n := s + r) hs
  have h2 := SectionInputCardBound.add_mul_add_three_le_cube (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end ArithmeticCore.FixedDegree2
