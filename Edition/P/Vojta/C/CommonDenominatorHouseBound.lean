/- Reading edition
Uses multiplicative height estimates to find a common positive denominator with explicit
bounds on its logarithm and the houses of the resulting algebraic integers.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds
import P.Vojta.T.TraceDualArithmeticBounds

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField Module
open StatementData (ht)

namespace CommonDenominatorHouseBound

theorem mulHeight_le_exp_degree_mul {E : Type} [Field E] [NumberField E] {N : ℕ} {h : ℝ} (hd : finrank ℚ E ≤ N)
    (h0 : 0 ≤ h) {x : E} (hx : ht x ≤ h) : Height.mulHeight₁ x ≤ Real.exp (N * h) := by
  rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
  apply Real.exp_le_exp.2
  rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx
  have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) h0
  linarith

theorem exp_pow_le_exp_quartic {N k : ℕ} {h : ℝ} (h0 : 0 ≤ h) (hk : k ≤ N + 1) :
    Real.exp (N * h) ^ k ≤ Real.exp ((N + 2) ^ 4 * h) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hn : k * N ≤ (N + 2) ^ 4 :=
    calc k * N ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (N + 2) ^ 2 := (sq _).symm
      _ ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hr : ((k * N : ℕ) : ℝ) ≤ ((N + 2) ^ 4 : ℕ) := by exact_mod_cast hn
  push_cast at hr
  calc (k : ℝ) * (N * h) = (k * N) * h := by ring
    _ ≤ (N + 2) ^ 4 * h := mul_le_mul_of_nonneg_right hr h0

end CommonDenominatorHouseBound

open CommonDenominatorHouseBound in
theorem common_denominator_house_bound : CommonDenominatorHouseBound := by
  intro E _ _ N h y hd hy h1 hyh
  classical
  have h0 : (0 : ℝ) ≤ h := by linarith
  set R : ℝ := Real.exp (N * h) with hRDef
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := fun x hx => mulHeight_le_exp_degree_mul hd h0 (hyh x hx)
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (ArithmeticCore.V.FourPointHypotheses.TraceSpanReconstruction.norm_embedding_le_mul_height3 x τ).trans (hmul x hx)
  choose hxPolar hNumNeZero hHeightLe41 hFactor15 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D : ℕ := ∏ x ∈ y, hxPolar x with hDEq11
  have hD0 : 0 < D := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (hNumNeZero x)
  have hDLe : (D : ℝ) ≤ R ^ N := by
    rw [hDEq11, Nat.cast_prod]
    calc ∏ x ∈ y, (hxPolar x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (hHeightLe41 x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  refine ⟨D, hD0, ?_, fun x hx => ⟨?_, fun τ => ?_⟩⟩
  ·
    have hDPos : (0 : ℝ) < D := by exact_mod_cast hD0
    rw [← Real.exp_le_exp, Real.exp_log hDPos]
    exact hDLe.trans (exp_pow_le_exp_quartic h0 (by omega))
  ·
    rw [hDEq11, ← Finset.mul_prod_erase y hxPolar hx, Nat.cast_mul, mul_comm (hxPolar x : E), mul_assoc]
    have hi : IsIntegral ℤ (((∏ x' ∈ y.erase x, hxPolar x' : ℕ) : ℤ) : E) := isIntegral_algebraMap
    push_cast at hi ⊢
    exact hi.mul (hFactor15 x)
  ·
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    calc (D : ℝ) * ‖τ x‖ ≤ R ^ N * R := mul_le_mul hDLe (hconj x hx τ) (norm_nonneg _) (by positivity)
      _ = R ^ (N + 1) := (pow_succ R N).symm
      _ ≤ Real.exp ((N + 2) ^ 4 * h) := exp_pow_le_exp_quartic h0 le_rfl

end ArithmeticCore.V.AtlasAssembly
