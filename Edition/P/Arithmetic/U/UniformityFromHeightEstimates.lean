/- Reading edition
Bounds orders of Galois-stable cyclic subgroups in terms of the field degree. Strong
uniformity follows from this uniform estimate, giving the determinant-one action and the
full action at unramified primes above the threshold.
-/

import P.Arithmetic.I.ImportedDegreeBoundTransfer
import P.Arithmetic.S.StrongUniformityDegreeEstimates
import P.Arithmetic.E.EllipticLevelHeightElimination

namespace ArithmeticCore.EllipticCurves.UniformityBounds

open ArithmeticResults ArithmeticResults.DegreeTheory ArithmeticCore.EllipticCurves.LevelEstimates Module

theorem height_estimate_of_degree_le {D D' : ℕ} (h : D ≤ D') : CyclicIsogenyBounds.BoundedDegreeHeightInequality D (levelConstant D') 1 :=
  fun _ _ _ hF t h0 h1 => affineHeight_le_level_bound (hF.trans h) t h0 h1

theorem one_le_height_constant (D : ℕ) : (1 : ℝ) ≤ levelConstant D :=
  Nat.one_le_cast.2 (one_le_two.trans (two_le_levelConstant D))

theorem stable_cyclic_order_bound_uniform : stableCyclicTorsionBound levelExponentBound :=
  uniform_degree_bound_of_level_estimate fun _ _ _ _ _ _ _ hm hcSpec2 hN =>
    level_bound_of_height_estimate (one_le_height_constant _) (height_estimate_of_degree_le (Nat.mul_le_mul_left 6 hm)) hcSpec2 hN

theorem level_le_degree_bound (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hcSpec2 : ¬ CyclicIsogenyBounds.HasNonScalarRationalEndomorphism W) (hN : CyclicIsogenyBounds.HasStableCyclicSubgroup W N) : N ≤ levelExponentBound (finrank ℚ K) := by
  have h1 : (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (CyclicIsogenyBounds.stripRegion (levelConstant (6 * finrank ℚ K)) 1
      (finrank ℚ K) : ℝ) ^ (CyclicIsogenyBounds.k1_2 + 2)) ^ (2 * 180 : ℝ) :=
    CyclicIsogenyBounds.IsShiftInvariant.bounded_degree_explicit_order_bound _ 1 (one_le_height_constant _) K (height_estimate_of_degree_le le_rfl) W N hcSpec2 hN
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (level_constant_le_bound le_rfl)
  generalize CyclicIsogenyBounds.k1_2 + 2 = k at h1 ⊢
  exact_mod_cast h1

end ArithmeticCore.EllipticCurves.UniformityBounds

theorem strong_uniformity : largePrimeTorsionGaloisImage :=
  ArithmeticCore.EllipticCurves.UniformityBounds.strong_uniformity_of_imported_bound
    (ArithmeticCore.EllipticCurves.UniformityBounds.transfer_uniform_degree_bound _ ArithmeticCore.EllipticCurves.UniformityBounds.stable_cyclic_order_bound_uniform)
