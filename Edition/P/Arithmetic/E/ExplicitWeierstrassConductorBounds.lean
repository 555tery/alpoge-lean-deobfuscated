/- Reading edition
Specializes a conditional abc estimate to bound the Weierstrass invariants, Faltings
height and Tamagawa product using the conductor. The separate modular parametrization
estimate still requires a modularity hypothesis.
-/

import P.Consequences.D.DivisibilityAndJointCorollaries
import P.Consequences.C.CombinedAndSecondaryBoundAssembly
import P.Arithmetic.E.ExplicitTowerConstantsPrimitiveRecursive

namespace ArithmeticCore.EllipticCurves.ConductorBounds

open StatementData ArithmeticResults ArithmeticResults.ConductorCount2  Real

theorem szpiro_bounds_given_abc : AbcCurveSizeBounds :=
  szpiro_bounds_of_divisibility_and_tamagawa conductor_pos_and_weighted_radical_dvd local_index_and_tamagawa_divisor_bounds

theorem conditional_modular_fiber_bound : ConditionalModularFiberBound :=
  modular_fiber_bound_of_conductor_divisibilities conductor_pos_and_weighted_radical_dvd conductor_dvd_1728_mul_weighted_radical

theorem importedRationalSzpiroBounds (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : ImportedIsGloballyMinimal W)
    (B : ℝ) (hB : B = importedSizeRoot (1 / ((n + 5 : ℕ) + 1)) (ArithmeticCore.ExplicitConstantsForm2.importedIntegerConstant (n + 5))
      (importedConductor (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ importedFaltingsHeightInt W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (importedTamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by
  subst hB
  refine szpiro_bounds_given_abc _ _ (by positivity) ?_ ?_ (ArithmeticCore.ExplicitConstantsForm2.natural_inequality_holds (n + 5)) W hΔ hW _ rfl
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ expTower 2 (12 * (n + 5) + 90))

end ArithmeticCore.EllipticCurves.ConductorBounds
