/- Reading edition
Proves that log|disc F|/[F:ℚ] is at most log|disc L|/[L:ℚ] for an extension L of F, using
the discriminant tower formula via the different ideal.
-/

module
public import P.AbelianHeights.T.ThetaModelHeightAndDiscriminant

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module

theorem log_root_discr_le_of_extension : rootDiscriminantMonotone := by
  intro F L _ _ _ _ _
  have hFinrank2 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have hDetNe6 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have hRankMul2 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have hDiscrTower : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, hFinrank2]
    push_cast
    ring
  have hLogL : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [hDiscrTower, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hLogDiffNonneg : 0 ≤ Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) :=
    Real.log_natCast_nonneg _
  have hDegreeAux8 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast hDetNe6
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [hLogL, hRankMul2]
  push_cast
  rw [div_le_div_iff₀ hDegreeAux8 (mul_pos hDegreeAux8 hn')]
  nlinarith [mul_nonneg hLogDiffNonneg hDegreeAux8.le]

end ArithmeticCore.AbelianHeights2
