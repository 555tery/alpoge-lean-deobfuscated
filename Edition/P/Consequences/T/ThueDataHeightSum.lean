/- Reading edition
Bounds the sum of rational logarithmic heights of polynomial coefficients, the right side,
the degree, and four shifted and unshifted solution coordinates.
-/

module
public import P.Consequences.H.HomogeneousEvalAuxiliarySystem
import P.Consequences.R.RationalQuotientHeightBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds
    ArithmeticResults.Curves2

private lemma log_height_int_cast_le_log {a : ℤ} {H : ℝ} (hH : 1 ≤ H) (ha : |(a : ℝ)| ≤ H) :
    logHeight₁ (a : ℚ) ≤ Real.log H := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le ha hH

theorem thue_data_log_height_sum_le {n H : ℕ} {φ : ℤ[X]} {m x y : ℤ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hφ : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0) (hy : y ≠ 0) :
    ∑ j, logHeight₁ (homogeneousParamValues n φ m j) + ∑ l, logHeight₁ (homogeneousPointValues x y l) ≤
      ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
        4 * Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
  have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hy
  have hxM : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have hyAux4 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : 1 ≤ max |(x : ℝ)| |(y : ℝ)| := hy1.trans hyAux4
  have hTwoM2 : (1 : ℝ) ≤ 2 * max |(x : ℝ)| |(y : ℝ)| := by linarith
  have hx' := abs_le.mp hxM
  have hy' := abs_le.mp hyAux4
  have hHeightSum3 : ∑ j, logHeight₁ (homogeneousParamValues n φ m j) ≤
      ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hc : ∑ i : Fin (n + 1), logHeight₁ (homogeneousParamValues n φ m (Sum.inl i)) ≤
        ∑ _i : Fin (n + 1), Real.log H := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine log_height_int_cast_le_log (by exact_mod_cast hH) ?_
      rw [← Int.cast_abs]; exact_mod_cast hφ i
    have hmm : logHeight₁ (homogeneousParamValues n φ m (Sum.inr 0)) ≤ Real.log |(m : ℝ)| :=
      log_height_int_cast_le_log (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm) le_rfl
    have hnn : logHeight₁ (homogeneousParamValues n φ m (Sum.inr 1)) ≤ Real.log n := by
      have h := log_height_int_cast_le_log (a := (n : ℤ)) (H := (n : ℝ)) (by exact_mod_cast hn)
        (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)])
      simpa [homogeneousParamValues] using h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    push_cast at hc
    linarith
  have hPoint4 : ∑ l, logHeight₁ (homogeneousPointValues x y l) ≤ 4 * Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
    have h0 : logHeight₁ (homogeneousPointValues x y (Sum.inl default)) ≤
        Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) :=
      log_height_int_cast_le_log hTwoM2 (by linarith)
    have h1 : logHeight₁ (homogeneousPointValues x y (Sum.inr 0)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) :=
      log_height_int_cast_le_log hTwoM2 (by linarith)
    have h2 : logHeight₁ (homogeneousPointValues x y (Sum.inr 1)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
      have h := log_height_int_cast_le_log (a := x + 1) hTwoM2
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      simpa [homogeneousPointValues] using h
    have h3 : logHeight₁ (homogeneousPointValues x y (Sum.inr 2)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
      have h := log_height_int_cast_le_log (a := y + 1) hTwoM2
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      simpa [homogeneousPointValues] using h
    linarith
  linarith

end ArithmeticResults.Integral
