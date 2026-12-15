/- Reading edition
Proves that the integer log height of zero vanishes and that of bounded naturals is
logarithmically bounded, derives consequences of the scale bounds, and collects real
inequalities of the form a ≤ (t − 1/R)·J.
-/

import P.Arithmetic.I.InertiaArgumentStepStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable [Size2]

namespace ThetaRelations2

theorem integer_log_height_zero3 : integerLogHeight 0 = 0 := by simp [integerLogHeight]

theorem integer_log_height_nat_cast_le (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    integerLogHeight (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have hLogProductNonneg : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : integerLogHeight (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem size_and_grid_log_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (hL : ScaleBounds3 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ Size2.sz k ∧ 2 / (Size2.sz k : ℝ) ≤ hEvalAux7 k / k ∧ hEvalAux7 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((hRename2 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ hEvalAux7 k / k * Size2.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeKCube : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : hEvalAux7 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold hEvalAux7; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have hCubeLeSize : 24 * (k:ℝ) ^ 3 ≤ Size2.sz k := by exact_mod_cast (show 24 * k ^ 3 ≤ Size2.sz k by have := Size2.hundred_le_lam k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem prodA {t R J : ℝ} (hIndexJ : 0 ≤ J) (ht : 1 / R ≤ t) : integerLogHeight 0 ≤ (t - 1 / R) * J := by
  rw [integer_log_height_zero3]; exact mul_nonneg (by linarith) hIndexJ

theorem leading_block_matrix_bound {a τ t e R J : ℝ} (hIndexJ : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hIndexJ
  linarith

theorem alpha_vanishes_on_grade_two {a t R J : ℝ} (ht : t = 1) (hIndexJ : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hIndexJ
  nlinarith

theorem two_mul_le_sub_inv_mul_of_eq_one {a t R J : ℝ} (ht : t = 1) (hIndexJ : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hIndexJ
  nlinarith

theorem ack_three_le_iterated_bound {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (hRLeJ2 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) hRLeJ2 hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem hMulLeftLe {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hRLeJ2 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have hRPos12 : 0 < R := by linarith
  have hJNonneg : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left hJNonneg hRPos12 hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJNonneg (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem mul_integer_log_height_zero_le2 {Q J : ℝ} (hIndexJ : 0 ≤ J) : Q * integerLogHeight 0 ≤ J := by rw [integer_log_height_zero3, mul_zero]; exact hIndexJ

theorem shiftedCentralBlock {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hIndexJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem ad_period_on_grade_two {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hIndexJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hRPos12 : 0 < R := by linarith
  have hJNonneg : 0 ≤ J := by nlinarith
  have hQPrimePos : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hQPrimePos hRPos12]; nlinarith
  have hQMulDivLe : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJNonneg
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJNonneg (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have hQMulRLeJ : Q * R ≤ J := by nlinarith
  nlinarith

end ThetaRelations2

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
