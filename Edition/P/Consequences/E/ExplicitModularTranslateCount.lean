/- Reading edition
Computes an auxiliary exponent as 186 and derives the bound 200 M² log(2M) for modular
translates taking pairwise distinct values on an uncountable set.
-/

module
public import P.Consequences.E.ExplicitModularAndEllipticHeightBounds
public import P.Consequences.S.SingleTranslateBoundProof
public import P.Consequences.E.ExplicitTranslateCountBound
public import P.Consequences.E.ExplicitWeightTwelveDivisorSeriesPair
public import P.Consequences.M.MeromorphicExceptionsOnCompactDisks
public import P.Consequences.P.PolynomialRelationsAmongModularTranslates
public import P.Consequences.C.CircleAveragesAndModularDecay
public import P.Consequences.I.IntegralSeriesCoefficientRecovery

@[expose] public section

namespace ArithmeticResults

open StatementData Real

private lemma log_two_aux_constant_eq : Nat.log 2 weightTwelvePairConstant = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [weightTwelvePairConstant]

private lemma aux_exponent_eq_186 : translateCountConstant weightTwelvePairConstant = 186 := by
  rw [translateCountConstant, log_two_aux_constant_eq]

theorem modular_translate_count_bound : ModularTranslateCountBound := by
  have hC : 1 ≤ weightTwelvePairConstant := by norm_num [weightTwelvePairConstant]
  have hAuxiliary6 : SingleTranslateCountBound (translateCountConstant weightTwelvePairConstant) :=
    single_translate_bound_of_disk_estimates weightTwelvePairConstant hC circle_bound_of_modular_domination integral_series_relation_bound
      explicit_weight_twelve_pair meromorphic_disk_of_finite_exceptions translate_bound_of_polynomial_relation
          translate_count_of_log_inequalities
  intro M w hM hw hinv m γ hγ
  have h := hAuxiliary6 M w hM hw hinv m γ hγ
  rw [aux_exponent_eq_186] at h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 0 ≤ log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ (M : ℝ) ^ 2 * log (2 * M) := mul_nonneg (by positivity) hlog
  have : ((186 : ℕ) : ℝ) * (M : ℝ) ^ 2 * log (2 * M) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hsq
  linarith

end ArithmeticResults
