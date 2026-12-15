/- Reading edition
Combines a complex period lower bound with an explicit invariant power estimate to derive
an abc-dependent upper bound for integral Faltings height.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

public section

namespace ArithmeticResults

open StatementData Real

private lemma invariant_size_int_map (W : WeierstrassCurve ℤ) :
    invariantSize (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp [invariantSize, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast,
    sq_abs]

private lemma scaled_abs_discr_le_twice_size (W : WeierstrassCurve ℤ) :
    1728 * |(W.Δ : ℝ)| ≤ 2 * max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h1 : 1728 * |(W.Δ : ℝ)| ≤ |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by
    calc 1728 * |(W.Δ : ℝ)| = |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
          rw [← hrel, abs_mul]; norm_num
      _ ≤ |(W.c₄ : ℝ) ^ 3| + |(W.c₆ : ℝ) ^ 2| := abs_sub _ _
      _ = |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by rw [abs_pow, abs_pow, sq_abs]
  have h2 := le_max_left (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  have h3 := le_max_right (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  linarith

private lemma faltings_height_le_log_size_div_twelve (hA : ComplexPeriodLowerBound) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hs : 0 < invariantSize (W.map (Int.castRingHom ℂ))) :
    importedFaltingsHeightInt W ≤ (1 / 12) * log (invariantSize (W.map (Int.castRingHom ℂ))) := by
  set V := W.map (Int.castRingHom ℂ)
  have hDeltaNe6 : V.Δ ≠ 0 := by simpa [V, WeierstrassCurve.map_Δ] using hΔ
  have hLow4 := hA V hDeltaNe6
  have hpos : 0 < invariantSize V ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hs _
  have hLogLe58 := log_le_log hpos hLow4
  rw [log_rpow hs] at hLogLe58
  unfold importedFaltingsHeightInt
  linarith

theorem explicit_faltings_of_invariant_bound : ExplicitFaltingsOfInvariantEstimate := by
  intro hA hG ε K hε hε' hK hN W hΔ hMin2
  have hS := hG ε K hε hε' hK hN W hΔ hMin2
  set s := invariantSize (W.map (Int.castRingHom ℂ))
  have hsize : s = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := invariant_size_int_map W
  have hValPos5 : 0 < |(W.Δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hs : 0 < s := by
    have := scaled_abs_discr_le_twice_size W
    rw [← hsize] at this
    linarith
  have hM :
      s ≤ 6 ^ 12 * (K * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
    refine le_trans ?_ hS
    rw [hsize]
    push_cast
    exact le_max_left _ _
  have h5 : 0 < 1 - 5 * ε := by linarith
  have hNBound : 0 < (curveWeightedRadical W : ℝ) := by
    rcases (Nat.cast_nonneg (curveWeightedRadical W) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero, zero_rpow (by linarith), mul_zero,
        zero_rpow (div_pos (by norm_num) h5).ne', mul_zero] at hM
      linarith
  have hPowMono3 : 0 < 36 * (curveWeightedRadical W : ℝ) := by positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos hPowMono3 _)
  have hLogLe58 := log_le_log hs hM
  rw [log_mul (by positivity) (rpow_pos_of_pos hX _).ne', log_rpow hX, log_mul hK0.ne'
    (rpow_pos_of_pos hPowMono3 _).ne', log_rpow hPowMono3, log_pow] at hLogLe58
  have hh := faltings_height_le_log_size_div_twelve hA W hΔ hs
  have key : (1 / 12 : ℝ) * (↑(12 : ℕ) * log 6 + 6 / (1 - 5 * ε) *
      (log K + (1 + ε) * log (36 * (curveWeightedRadical W : ℝ)))) =
      log 6 + (log K + (1 + ε) * log (36 * (curveWeightedRadical W : ℝ))) / (2 * (1 - 5 * ε)) := by
    field_simp
    push_cast
    ring
  linarith [key]

end ArithmeticResults
