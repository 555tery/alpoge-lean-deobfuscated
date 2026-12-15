/- Reading edition
Derives an explicit bound for the twelfth root of the invariant size of a globally minimal
integral Weierstrass curve from the natural number abc inequality.
-/

module
public import P.Consequences.E.ExplicitModularAndEllipticHeightBounds
public import P.Consequences.A.AbcBoundForIntegerTriples
public import P.Consequences.W.WeightedRadicalToInvariantPower
public import P.Consequences.M.MinimalModelCommonScale
public import P.Consequences.W.WeightedRadicalBoundFromScaledAbc

@[expose] public section

namespace ArithmeticResults

open StatementData Real

private theorem invariant_power_bound_of_natural_inequality {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : AbcInequalityAt ε K) : ExplicitInvariantPowerBound ε K :=
  invariant_power_of_radical_power ε K hε hε' hK minimal_model_common_scale_bound
    (gcd_scaled_abc_implies_radical_bound ε K hε hε' hK (abc_bound_implies_gcd_scaled_bound ε K h))

private theorem invariant_size_map_int_eq (W : WeierstrassCurve ℤ) :
    invariantSize (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp only [invariantSize, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem invariant_size_le_of_power_bound {ε K : ℝ} (hG : ExplicitInvariantPowerBound ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hIntegralMin : ImportedIsGloballyMinimal W) :
    invariantSize (W.map (Int.castRingHom ℂ)) ≤
      6 ^ 12 * (K * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  refine le_trans ?_ (hG W hΔ hIntegralMin)
  rw [invariant_size_map_int_eq]
  push_cast
  exact le_max_left _ _

private theorem twelfth_root_power_bound_eq {ε X : ℝ} (hε' : ε < 1 / 5) (hX : 0 ≤ X) :
    ((6 : ℝ) ^ 12 * X ^ (6 / (1 - 5 * ε))) ^ (1 / 12 : ℝ) =
      6 * X ^ (1 / (2 * (1 - 5 * ε))) := by
  have hNonzero : (1 - 5 * ε) ≠ 0 := by linarith
  rw [mul_rpow (by positivity) (rpow_nonneg hX _), ← rpow_mul hX, ← rpow_natCast,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  · norm_num
  · congr 1
    field_simp
    ring

theorem abc_to_invariant_bound : AbcToInvariantBound := by
  intro ε K hε hε' hK hEstimate20 W hΔ hIntegralMin
  have hS := invariant_size_le_of_power_bound (invariant_power_bound_of_natural_inequality hε hε' hK hEstimate20) W hΔ hIntegralMin
  have hX : 0 ≤ K * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have hS0 : 0 ≤ invariantSize (W.map (Int.castRingHom ℂ)) := by
    rw [invariant_size_map_int_eq]
    positivity
  calc invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ)
      ≤ (6 ^ 12 * (K * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) ^
          (1 / 12 : ℝ) := rpow_le_rpow hS0 hS (by norm_num)
    _ = importedSizeRoot ε K (curveWeightedRadical W) := by
      rw [twelfth_root_power_bound_eq hε' hX, importedSizeRoot]

end ArithmeticResults
