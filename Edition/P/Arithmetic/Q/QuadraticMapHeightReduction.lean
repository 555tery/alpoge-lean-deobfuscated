/- Reading edition
Derives the quadratic map height estimate from elementary height identities using an
intermediate bound for the transformation y ↦ 1 − 2/(y + 1).
-/

import P.Arithmetic.A.AbcHeightStatementsAndReductions

namespace ArithmeticCore.F
open NumberField

theorem ht_one_sub_two_div_add_one_le (hL : DegreeEstimates) (F : Type) [Field F] [NumberField F] (y : F) :
    StatementData.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ StatementData.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith

theorem quad_height_reduction : QuadHeightReduction := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have hOneAddXNeZero : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, hYDef⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : StatementData.ht Y ≤ StatementData.ht X + 3 * Real.log 2 := hYDef ▸ ht_one_sub_two_div_add_one_le hL F X
  have hEnergyEq : energy X = -(Y ^ 2) + 1 := by
    rw [hYDef]; simp only [energy]; field_simp; ring
  have hYSqEq : Y ^ 2 = -(energy X) + 1 := by rw [hEnergyEq]; ring
  have hYAddOne : Y + 1 = 2 * (X + 1)⁻¹ := by rw [hYDef]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [hYAddOne]; field_simp; ring
  have hHeightXLe : StatementData.ht X ≤ StatementData.ht Y + 3 * Real.log 2 := hXY ▸ ht_one_sub_two_div_add_one_le hL F Y
  have S := (hL F Y).2.2.2.1
  have hNegYSqHeight := (hL F (-(Y ^ 2))).1
  have hYSqHeight := (hL F (Y ^ 2)).2.2.2.2
  have hNegEnergyHeight := (hL F (-(energy X))).1
  have hEnergyHeight := (hL F (energy X)).2.2.2.2
  rw [← hEnergyEq] at hNegYSqHeight
  rw [← hYSqEq] at hNegEnergyHeight
  constructor <;> linarith

end ArithmeticCore.F
