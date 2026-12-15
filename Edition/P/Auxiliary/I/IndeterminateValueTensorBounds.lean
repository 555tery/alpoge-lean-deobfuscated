/- Reading edition
Splits a half-delta function into rational, integer and remainder tensors and bounds their
total absolute size polynomially in the alphabet cardinality, with an auxiliary numeric
inequality.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCostsPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory

open TensorWordExpansion

namespace AuxiliaryBounds9

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def indeterminateValues2 (D : (CellSide → Q) → ℚ) (Z : (CellSide → Q) → ℤ) : Fin 3 → (CellSide → Q) → ℚ :=
  ![(2 : ℚ) • D, fun z => oppositeSideDelta Q z - 2 * D z - 2 * Z z, fun z => 2 * Z z]

omit [DecidableEq Q] in
theorem sum_abs_le_card_pow {T : (CellSide → Q) → ℚ} {t : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ t) :
    ∑ z, |(T z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ 4 * t :=
  (sum_le_card_nsmul _ _ _ fun z _ => h z).trans (le_of_eq (by simp))

theorem split_satisfies_bounds (hQ : 2 ≤ Fintype.card Q) {K : ℕ} {D : (CellSide → Q) → ℚ} {Z : (CellSide → Q) → ℤ}
    (hE : ∀ z, |(oppositeSideDelta Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6)
    (hD : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) :
    Split2 (indeterminateValues2 D Z) (1 / Fintype.card Q) ((Fintype.card Q : ℝ) ^ (K + 7)) := by
  have c2 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hQ
  set c : ℝ := (Fintype.card Q : ℝ)
  have c0 : 0 < c := by linarith
  have hK : 1 ≤ c ^ K := one_le_pow₀ (by linarith)
  have hInvCPowSixLeOne : 1 / c ^ 6 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  have hL : ∀ z, |(indeterminateValues2 D Z 1 z : ℝ)| ≤ 2 * (1 / c ^ 6) ∧ |(indeterminateValues2 D Z 0 z : ℝ)| ≤
      2 ^ 3 * c ^ K ∧ |(indeterminateValues2 D Z 2 z : ℝ)| ≤ 2 ^ 3 * c ^ K := fun z => by
    cases abs_le.1 (hE z)
    cases abs_le.1 (hD z)
    obtain ⟨hOppositeDeltaNonneg, hOppositeDeltaLeOne⟩ : 0 ≤ (oppositeSideDelta Q z : ℝ) ∧ (oppositeSideDelta Q z : ℝ) ≤ 1 := by
      unfold oppositeSideDelta; split_ifs <;> norm_num
    simp only [indeterminateValues2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  have hB : c ^ 4 * (2 ^ 3 * c ^ K) ≤ c ^ (K + 7) := by
    rw [show c ^ (K + 7) = c ^ 4 * (c ^ 3 * c ^ K) by ring]
    gcongr
  refine ⟨funext fun z => ?_, fun z => ⟨Z z, by simp [indeterminateValues2]⟩, ?_,
    div_le_one_of_le₀ (by linarith) (by linarith), one_le_pow₀ (by linarith),
    (sum_abs_le_card_pow fun z => (hL z).2.1).trans hB, (sum_abs_le_card_pow fun z => (hL z).2.2).trans hB⟩
  · simp [indeterminateValues2]; ring
  · refine (sum_abs_le_card_pow fun z => (hL z).1).trans ?_
    field_simp
    nlinarith [pow_pos c0 4]

theorem power_constant_le_half {c : ℝ} {K : ℕ} (hc : 2 * 3 ^ (2 * K + 1 + 2) ≤ c) :
    3 ^ (2 * K + 1 + 2) * (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 ≤ 1 / 2 := by
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h : (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 = 1 / c := by
    rw [← pow_mul, mul_comm K 2, one_div_pow, pow_succ]; field_simp
  rw [mul_assoc, h, mul_one_div, div_le_iff₀ c0]
  linarith

end AuxiliaryBounds9

end AuxiliaryTheory
