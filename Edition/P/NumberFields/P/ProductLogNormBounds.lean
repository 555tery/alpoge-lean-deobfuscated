/- Reading edition
Proves subadditivity of integer log height and of log norm over products and finite
products, then derives log norm bounds for selected products in the factor extension.
-/

import P.NumberFields.E.ExtendedSystemBoundStatements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open NumberField

private theorem integer_log_height_mul_le8 (a b : ℤ) : ArithmeticCore.integerLogHeight (a * b) ≤ ArithmeticCore.integerLogHeight a + ArithmeticCore.integerLogHeight b := by
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem log_norm_mul_le {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    logNorm2 (x * y) ≤ logNorm2 x + logNorm2 y := by
  unfold logNorm2
  rw [map_mul, ← add_div]
  gcongr
  exact integer_log_height_mul_le8 _ _

private theorem log_norm_prod_le {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α] (t : Finset α)
    (f : α → 𝓞 F) : logNorm2 (∏ i ∈ t, f i) ≤ ∑ i ∈ t, logNorm2 (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [logNorm2, ArithmeticCore.integerLogHeight]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_norm_mul_le _ _).trans (add_le_add le_rfl ih)

private theorem extended_degree_bound_cast (k : ℕ) : (extendedDegreeBound2 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [extendedDegreeBound2]

theorem extended_stage_and_norm_bounds : ExtendedStageAndNormBounds := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk hBound hL hImageMem hM hMHyp hm
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPos : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, hProp⟩ := hImageMem j hj
    obtain ⟨-, hUSpec, hVSpec, -⟩ := hm ⟨j, hj⟩
    have hExtendedEq : extendedPoint4 z U V (extendedStageVariable u s j) = U ⟨j, hj⟩ := by simp [extendedStageVariable, hj, extendedPoint4]
    rw [hExtendedEq]
    refine ⟨?_, hUSpec, div_nonneg hγ zero_le_two, ?_⟩
    · unfold extendedDegreeBound2
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (logNorm2 (U ⟨j, hj⟩) / J) := by
        refine hProp.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (logNorm2 (U ⟨j, hj⟩) / (2 * J)) = g j * (logNorm2 (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [extended_degree_bound_cast, h3]
      linarith
  · have hsum : ∑ j, logNorm2 (m j) ≤ J := by
      calc ∑ j, logNorm2 (m j) ≤ ∑ _j : Fin s, Real.log (9 * balanceConstant F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * balanceConstant F ^ 2) := by simp
        _ ≤ J := by
          by_cases hLogNonneg58 : 0 ≤ Real.log (9 * balanceConstant F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hLogNonneg58).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc logNorm2 (M * ∏ j, m j) ≤ logNorm2 M + ∑ j, logNorm2 (m j) :=
          (log_norm_mul_le _ _).trans (add_le_add le_rfl (log_norm_prod_le _ _))
      _ ≤ k * J + J := add_le_add hMHyp hsum
      _ ≤ (extendedDegreeBound2 k : ℝ) * (2 * J) := by
        rw [extended_degree_bound_cast]
        nlinarith [mul_nonneg (sub_nonneg.2 hOneLeK) hBound.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hOneLeK) (sub_nonneg.2 hOneLeK)) hBound.le]

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
