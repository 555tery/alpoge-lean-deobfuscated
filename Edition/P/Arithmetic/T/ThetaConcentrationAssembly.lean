/- Reading edition
Proves the elementary inequality 1/√(2πy/(48p)) ≤ 5√(p/y) for positive p and y, then uses
it to combine supplied estimates into a theta concentration statement.
-/

module
public import P.Arithmetic.U.UnaryThetaConcentrationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Real UpperHalfPlane ArithmeticResults

namespace L1L2ComparisonAssembly

private lemma inv_sqrt_le_five_sqrt_ratio {p y : ℝ} (hp : 0 < p) (hy : 0 < y) :
    1 / √(2 * π * y / (48 * p)) ≤ 5 * √(p / y) := by
  have hβ : 0 < 2 * π * y / (48 * p) := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hβ), show (5 : ℝ) = √25 by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num),
    ← Real.sqrt_mul (by positivity), show (1 : ℝ) = √1 from Real.sqrt_one.symm]
  apply Real.sqrt_le_sqrt
  rw [show 25 * (p / y) * (2 * π * y / (48 * p)) = 25 * π / 24 by field_simp; ring]
  nlinarith [Real.pi_gt_three]

end L1L2ComparisonAssembly

open L1L2ComparisonAssembly in
theorem theta_concentration_of_estimates : L1L2ComparisonAssembly := by
  intro hEstimate15 hSBound2 hEstimateAux18 p _ c τ hp hτ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hy : 0 < τ.im := τ.im_pos
  set β := 2 * π * τ.im / (48 * p) with hBetaDef
  have hβ : 0 < β := by positivity
  have h1 := hEstimate15 p c τ
  have h2 := hSBound2 p c τ hp hτ
  have h3 := hEstimateAux18 c β hβ
  rw [show 2 * β = 4 * π * τ.im / (48 * p) by rw [hBetaDef]; ring] at h3
  have h4 := inv_sqrt_le_five_sqrt_ratio hp0 hy
  have hS1 : 0 ≤ ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS2 : 0 ≤ ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hs : 0 ≤ √(p / τ.im) := Real.sqrt_nonneg _
  have hi : 0 ≤ 1 / √β := by positivity
  calc (∑ x : ZMod p, ‖unaryThetaComponent c τ x‖) ^ 2 ≤ shiftedGaussianSum c β ^ 2 := pow_le_pow_left₀ hS1 h1 2
    _ ≤ 4 * (1 + 1 / √β) * (2 * ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2) :=
        h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ 100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right h4 hS2]

end ArithmeticCore.ExtendedVars.RationalPlaces
