/- Reading edition
For X ≠ −1 in a number field, proves that the logarithmic height of 4X/(1 + X)² differs
from twice the height of X by at most five.
-/

import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.AdditionalResults.A.AbcAndUniformHeightStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open NumberField

theorem elementary_height_bounds (F : Type) [Field F] [NumberField F] (y : F) :
    StatementData.ht (y + 1) ≤ StatementData.ht y + Real.log 2 ∧ StatementData.ht (2 * y) ≤ StatementData.ht y + Real.log 2 ∧
      StatementData.ht y⁻¹ = StatementData.ht y ∧ StatementData.ht (y ^ 2) = 2 * StatementData.ht y ∧
      StatementData.ht (-y) = StatementData.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have hWeightEq : ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F :=
    mod_cast totalWeight_eq_finrank F
  have h2 : Height.logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have := Height.logHeight₁_add_le (1 : F) 1
    rw [Height.logHeight₁_one, hWeightEq] at this
    norm_num at this ⊢
    linarith
  have h1 := Height.logHeight₁_add_le y (1 : F)
  rw [Height.logHeight₁_one, hWeightEq] at h1
  have h3 := Height.logHeight₁_mul_le (2 : F) y
  have key (a b : ℝ) (h : a ≤ Module.finrank ℚ F * Real.log 2 + b) :
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  unfold StatementData.ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_neg]
  exact ⟨key _ _ (by linarith), key _ _ (by linarith), rfl, by push_cast; ring, rfl⟩

private theorem height_two_mul_inv_add_one_sub_one {F : Type} [Field F] [NumberField F] (y : F) :
    StatementData.ht (2 * (1 + y)⁻¹ - 1) ≤ StatementData.ht y + 3 * Real.log 2 := by
  obtain ⟨A, -, -, -, -⟩ := elementary_height_bounds F y
  obtain ⟨-, -, B, -, -⟩ := elementary_height_bounds F (y + 1)
  obtain ⟨-, C, -, -, -⟩ := elementary_height_bounds F (y + 1)⁻¹
  obtain ⟨-, -, -, -, D⟩ := elementary_height_bounds F (2 * (y + 1)⁻¹)
  obtain ⟨E, -, -, -, -⟩ := elementary_height_bounds F (-(2 * (y + 1)⁻¹))
  obtain ⟨-, -, -, -, G⟩ := elementary_height_bounds F (-(2 * (y + 1)⁻¹) + 1)
  have e : 2 * (1 + y)⁻¹ - 1 = -(-(2 * (y + 1)⁻¹) + 1) := by rw [add_comm y]; ring
  calc StatementData.ht (2 * (1 + y)⁻¹ - 1) = StatementData.ht (-(2 * (y + 1)⁻¹) + 1) := e ▸ G
    _ ≤ StatementData.ht (2 * (y + 1)⁻¹) + Real.log 2 := D ▸ E
    _ ≤ StatementData.ht (y + 1) + Real.log 2 + Real.log 2 := by
      gcongr
      exact B ▸ C
    _ ≤ StatementData.ht y + Real.log 2 + Real.log 2 + Real.log 2 := by gcongr
    _ = StatementData.ht y + 3 * Real.log 2 := by ring

theorem quadraticTransform_height_bounds {F : Type} [Field F] [NumberField F] (X : F) (hX : X ≠ -1) :
    2 * StatementData.ht X - 5 ≤ StatementData.ht (quadraticTransform X) ∧ StatementData.ht (quadraticTransform X) ≤
        2 * StatementData.ht X + 5 := by
  have hX1 : 1 + X ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_right h)
  have hSevenLog : 7 * Real.log 2 < 5 := by linarith [Real.log_two_lt_d9]
  set Y := 2 * (1 + X)⁻¹ - 1 with hYDef
  have hXY : 2 * (1 + Y)⁻¹ - 1 = X := by
    rw [hYDef, add_sub_cancel]
    field_simp
    ring
  have hEqNegSq : quadraticTransform X = -(Y ^ 2) + 1 := by
    rw [quadraticTransform, hYDef]
    field_simp
    ring
  have hY := height_two_mul_inv_add_one_sub_one Y
  rw [hXY] at hY
  have hX' := height_two_mul_inv_add_one_sub_one X
  rw [← hYDef] at hX'
  obtain ⟨-, -, -, hsq, -⟩ := elementary_height_bounds F Y
  obtain ⟨hNegSqFirst, -, -, -, -⟩ := elementary_height_bounds F (-(Y ^ 2))
  obtain ⟨-, -, -, -, hSqLast⟩ := elementary_height_bounds F (Y ^ 2)
  obtain ⟨hNegFirst, -, -, -, -⟩ := elementary_height_bounds F (-quadraticTransform X)
  obtain ⟨-, -, -, -, hPosLast⟩ := elementary_height_bounds F (quadraticTransform X)
  rw [← hEqNegSq, hSqLast, hsq] at hNegSqFirst
  rw [show -quadraticTransform X + 1 = Y ^ 2 by rw [hEqNegSq]; ring, hPosLast, hsq] at hNegFirst
  have lin (a b c : ℝ) (hab : a ≤ b + 3 * Real.log 2) (hba : b ≤ a + 3 * Real.log 2)
      (hcb : c ≤ 2 * b + Real.log 2) (hbc : 2 * b ≤ c + Real.log 2) :
      2 * a - 5 ≤ c ∧ c ≤ 2 * a + 5 := by
    constructor <;> linarith
  exact lin _ _ _ hY hX' hNegSqFirst hNegFirst

end ArithBounds.NumberFieldReduction2
