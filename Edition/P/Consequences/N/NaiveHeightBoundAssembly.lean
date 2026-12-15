/- Reading edition
Combines several height and conductor hypotheses into a bound on the naive curve height
over number fields, using an explicit linear rearrangement and the estimate log 1728 ≤ 28.
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Real Module

private lemma linear_bound_rearrange {n X T a D : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (h : (1 - 5 * (1 / (36 * n + 40 + 1))) / 6 * X ≤
      (1 + 1 / (36 * n + 40 + 1)) * (T + 8) + a * (1 + D)) :
    X ≤ (6 + 1 / (n + 1)) * T + 56 + 7 * (a * (1 + D)) := by
  have hc : 0 < 36 * n + 41 := by linarith
  have hm : 0 < n + 1 := by linarith
  have e1 : (1 - 5 * (1 / (36 * n + 40 + 1))) / 6 = 6 * (n + 1) / (36 * n + 41) := by
    field_simp; ring
  have e2 : 1 + 1 / (36 * n + 40 + 1) = (36 * n + 42) / (36 * n + 41) := by
    field_simp; ring
  rw [e1, e2] at h
  have hk : 0 < (36 * n + 41) / (6 * (n + 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hk.le
  have l1 : (36 * n + 41) / (6 * (n + 1)) * (6 * (n + 1) / (36 * n + 41) * X) = X := by
    field_simp
  have hExpandEq : (36 * n + 41) / (6 * (n + 1)) *
      ((36 * n + 42) / (36 * n + 41) * (T + 8) + a * (1 + D)) =
        (6 + 1 / (n + 1)) * (T + 8) + (36 * n + 41) / (6 * (n + 1)) * (a * (1 + D)) := by
    field_simp; ring
  rw [l1, hExpandEq] at hmul
  have hRatioLe : (36 * n + 41) / (6 * (n + 1)) ≤ 7 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hp : 0 ≤ a * (1 + D) := by positivity
  have hRatioLeSevenMul : (36 * n + 41) / (6 * (n + 1)) * (a * (1 + D)) ≤ 7 * (a * (1 + D)) :=
    mul_le_mul_of_nonneg_right hRatioLe hp
  have hδ : 1 / (n + 1) ≤ 1 := by rw [div_le_one hm]; linarith
  have hDistrib : (6 + 1 / (n + 1)) * (T + 8) = (6 + 1 / (n + 1)) * T + 8 * (6 + 1 / (n + 1)) := by
    ring
  linarith

private lemma log_abs_discr_nonneg11 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma log_1728_le : log (1728 : ℝ) ≤ 28 := by
  have h1 : log (1728 : ℝ) ≤ log ((2 : ℝ) ^ 11) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  push_cast at h1
  linarith

theorem naive_height_bound_of_hypotheses : SecondarySharpOfUniformInputs := by
  intro hFirstHyp hSecondHyp hThirdHyp hEstimateAux8 A hA
  have key : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (logMinDisc2 W) (ht (jInv2 W) - log 1728) ≤
          (6 + 1 / ((m : ℝ) + 1)) * logTameCond2 W + 56 +
            7 * ((A d (szpiroIndex2 m) : ℝ) * (1 + log |(discr F : ℝ)|)) := by
    intro d m F _ _ hd W hΔ
    have hidx : ((szpiroIndex2 m : ℕ) : ℝ) = 36 * (m : ℝ) + 40 := by
      simp only [szpiroIndex2]; push_cast; ring
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hε0 : (0 : ℝ) < 1 / ((szpiroIndex2 m : ℝ) + 1) := by rw [hidx]; positivity
    have hInvLtFifth : 1 / ((szpiroIndex2 m : ℝ) + 1) < 1 / 5 := by
      rw [hidx, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h := hFirstHyp d _ _ hε0 hInvLtFifth (hA d (szpiroIndex2 m)) hSecondHyp hThirdHyp hEstimateAux8 F hd W hΔ
    rw [hidx] at h
    exact linear_bound_rearrange hm (Nat.cast_nonneg _) (log_abs_discr_nonneg11 F) h
  have hfin : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (logMinDisc2 W) (ht (jInv2 W) - log 1728) + log 1728 ≤
          (6 + 1 / ((m : ℝ) + 1)) * logTameCond2 W +
            (jHeightConstant A d m : ℝ) * (1 + log |(discr F : ℝ)|) := by
    intro d m F _ _ hd W hΔ
    have hk := key d m F hd W hΔ
    have hD := log_abs_discr_nonneg11 F
    have hl := log_1728_le
    simp only [jHeightConstant]
    push_cast
    have e : 7 * ((A d (szpiroIndex2 m) : ℝ) + 12) * (1 + log |(discr F : ℝ)|) =
        7 * ((A d (szpiroIndex2 m) : ℝ) * (1 + log |(discr F : ℝ)|)) + 84 +
          84 * log |(discr F : ℝ)| := by ring
    rw [e]
    linarith
  have hLog1728Nonneg : 0 ≤ log (1728 : ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨fun d m F _ _ hd W hΔ => ?_, fun d m F _ _ hd W hΔ => ?_⟩
  · have := hfin d m F hd W hΔ
    have := le_max_left (logMinDisc2 W) (ht (jInv2 W) - log 1728)
    linarith
  · have := hfin d m F hd W hΔ
    have := le_max_right (logMinDisc2 W) (ht (jInv2 W) - log 1728)
    linarith

end ArithmeticResults
