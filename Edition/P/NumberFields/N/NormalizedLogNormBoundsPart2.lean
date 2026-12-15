/- Reading edition
Shows the logarithmic norm of an algebraic integer is nonnegative, and that for admissible
rule coordinates each normalized log norm of a placed value lies in the unit interval.
-/

import P.NumberFields.S.ScaledWittComparisonAndGradeExposurePart2

namespace ArithmeticCore.NumberFields
open NumberField

theorem log_norm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm2 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

theorem normalized_logNorm_mem_Icc {F : Type} [Field F] [NumberField F] {T : RuleSystem} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (hIndexJ : 0 < J) (hV : AdmissibleRuleCoordinates T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, logNorm2 (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have hFCondition := (hV.sum_product_of_injective_placement r hr f hf).2
  have hTauLeOne : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left hIndexJ.le (by linarith)
  have h0 := log_norm_nonneg (y r.z f.ϖ)
  exact ⟨div_nonneg h0 hIndexJ.le, (div_le_one hIndexJ).2 (by linarith)⟩

end ArithmeticCore.NumberFields
