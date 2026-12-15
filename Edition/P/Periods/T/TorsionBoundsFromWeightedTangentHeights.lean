/- Reading edition
Combines weighted tangent height estimates with fiber separation and finite sums to obtain
uniform rational torsion bounds in terms of dimension and field degree.
-/

import P.Periods.T.ThetaTraceBoundsForFixedClasses
import P.Periods.T.ThetaPointAndTangentHeightInequality
import P.Periods.T.TorsionCountViaThetaSystems
import P.Periods.T.ThetaPairingCompatibilityAndInduction

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open Finset

private theorem le_double_sum_of_add_le (f : ℕ → ℕ → ℕ) {g k t : ℕ} (h : g + k ≤ t) :
    f g k ≤ ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ =>
      Nat.zero_le _) (mem_range.2 (by omega)))

theorem GaloisThetaSystem.VanishingOnFixedImpliesZero2.fixed_points_encard_le_of_separation {e : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (coneMetricMatrix : HeightFunctions.EliminationBound e C)
    {g k t : ℕ} {X : GaloisThetaSystem g k ⊤} (ht : g + k ≤ t) (h : X.VanishingOnFixedImpliesZero2 (uniformSeparationMultiple e t)) :
    X.fixedPoints2.encard ≤ uniformFixedClassBound e C t := by
  have hAuxBound : 8 ∣ 2 * reductionConstant g :=
    ((pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)).mul_right _).mul_left 2
  refine (h.encard_le_bound coneMetricMatrix (theta_tangent_height_bound le_rfl ((by norm_num : 4 ∣ 8).trans hAuxBound))
    (by rw [reductionConstant]; positivity) hAuxBound (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) rfl rfl
    ((Nat.factorial_dvd_factorial ?_).mul_left 2)).trans (Nat.cast_le.2 ?_)
  · refine le_trans ?_ (le_double_sum_of_add_le _ ht)
    exact le_rfl
  · unfold uniformFixedClassBound
    refine le_trans ?_ (le_double_sum_of_add_le _ ht)
    exact le_rfl

theorem torsion_bound_of_tangent_height : TorsionBoundOfWeightedTangentHeights := by
  intro e C coneMetricMatrix g d K _ A hK hA
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := exists_arithmetic_theta_system_torsion A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := arithmetic_theta_index_reduction _ Γ X i₀
  have hG : 8 * dimension6 A * Γ.index ≤ 8 * g * levelEightFactorialBound (g + d) := by gcongr
  have bound :=
    encard_le_iterate_step projection_dimension_reduction (c := fun t => (relationSquareBound (t + uniformSeparationMultiple e t)).factorial)
    (B := uniformFixedClassBound e C) (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => (em _).imp
      (GaloisThetaSystem.VanishingOnFixedImpliesZero2.fixed_points_encard_le_of_separation coneMetricMatrix ht) (X.exists_compatible_projection_of_not_separates
        (Nat.add_le_add_right ht _)
        (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _))) _ _ 1 Y hG
          (Nat.lt_succ_of_le hG)
  rw [Nat.cast_one, one_mul] at bound
  have k := hX.trans (hY.trans bound)
  exact ⟨(encard_rationalTorsion_le_fixedTorsion A).trans k, k⟩

end Reduction24
