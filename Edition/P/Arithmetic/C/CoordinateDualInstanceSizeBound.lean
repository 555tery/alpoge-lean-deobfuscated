/- Reading edition
Combines certificate depth and elimination degree estimates with lower bounds on the
auxiliary length to bound the imported instance size.
-/

import P.Arithmetic.C.CoordinateDualTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.E.TowerArith

namespace InstanceSizeBelow

theorem auxiliary_length_lower_bounds (q t : ℕ) :
    LocalCertificateExistence.rootAuxiliaryOffset q ≤ auxiliaryLength2 q t ∧ exponentR2 q t ≤ auxiliaryLength2 q t ∧ 20 ≤ auxiliaryLength2 q t := by
  have hs : LocalCertificateExistence.rootAuxiliaryOffset q = 7 * q + 40 := by
    simp only [LocalCertificateExistence.rootAuxiliaryOffset, LocalCertificateExistence.matrixAuxiliaryOffset, LocalCertificateExistence.firstPowerExponent, LocalCertificateExistence.secondPowerExponent]; ring
  have hl : auxiliaryLength2 q t = 6 * (t + 1) * (q + 1) * (LocalCertificateExistence.rootAuxiliaryOffset q + 1) := rfl
  rw [hl, exponentR2, hs]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (q * t), Nat.zero_le t, Nat.zero_le q]

end InstanceSizeBelow

theorem instance_size_below : InstanceSizeBelow := by
  intro d q t _ hm hκ
  obtain ⟨hsAux7, hrAux, hLogNonneg4⟩ := InstanceSizeBelow.auxiliary_length_lower_bounds q t
  have e : dimensionBound2 d q t = annihilatingPolynomialDegreeBound d q (exponentR2 q t) (LocalCertificateExistence.rootAuxiliaryOffset q) (auxiliaryLength2 q t) (specializedCertificateDepth q t)
      (specializedEliminationBound q t) := rfl
  have hScale8 : towerInput2 d q t = d + q + auxiliaryLength2 q t := rfl
  rw [e]
  generalize towerInput2 d q t = y at hm hκ hScale8 ⊢
  generalize specializedEliminationBound q t = κ at hκ ⊢
  generalize specializedCertificateDepth q t = m at hm ⊢
  generalize auxiliaryLength2 q t = l at hsAux7 hrAux hLogNonneg4 hScale8 ⊢
  generalize exponentR2 q t = r at hrAux ⊢
  generalize LocalCertificateExistence.rootAuxiliaryOffset q = s at hsAux7 ⊢
  have hy : 20 ≤ y := by omega
  have n₀ := @tower_bound_of_le_two_pow_twenty 0 y hy
  have n := @tower_bound_of_le_two_pow_twenty 1 y hy
  have Y : ImportedBelow 0 y 0 y := tower_bound_of_le_two_pow Nat.lt_two_pow_self.le
  have L : ImportedBelow 0 y 0 l := Y.of_le2 (by omega)
  have D : ImportedBelow 0 y 0 d := Y.of_le2 (by omega)
  have Q : ImportedBelow 0 y 0 q := Y.of_le2 (by omega)
  have S : ImportedBelow 0 y 0 s := Y.of_le2 (by omega)
  have R : ImportedBelow 0 y 0 r := Y.of_le2 (by omega)
  have M : ImportedBelow 0 y 6 m := tower_bound_of_le_two_pow (by omega)
  have hSqLeCube := M.add (n₀ 1)
  have T := (n₀ 8).mul (hSqLeCube.pow 2)
  have K' := ((n₀ 4).mul Q).mul hSqLeCube
  have C := hSqLeCube.mul (((n₀ 2).mul T).mul (L.add S))
  have G : ImportedBelow 0 y 14 (initialVanishingOrder s l m) :=
    ((T.mul L).of_le2 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).mono (by decide)
  have A : ImportedBelow 0 y 16 (initialNumeratorDegree q s l m) := (K'.mul G).mono (by decide)
  have E : ImportedBelow 1 y 42 (initialNumeratorDegree q s l m + κ + 1) := by
    have E' : ImportedBelow 1 y 42 (initialNumeratorDegree q s l m + (κ + 1)) := (A.up.add hκ).mono (by decide)
    rwa [← add_assoc] at E'
  have P : ImportedBelow 1 y 44 (stageVanishingOrder d q s l m κ (d + 1)) :=
    ((((n 8).mul D.up).compare_rescaled_matrices (D.add (n₀ 1))).mul E).mono (by decide)
  have Z : ImportedBelow 0 y 22 (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m) := ((K'.add C).add A).mono (by decide)
  have F := ((((n 100).mul D.up).mul Q.up).mul (R.up.pow 4)).mul (Z.up.add P)
  exact F.mono (by decide)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
