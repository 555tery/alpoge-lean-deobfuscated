/- Reading edition
Bounds the imported degree function by a triple exponential and derives strong uniformity
and a uniform degree bound from their respective input estimates.
-/

import P.Arithmetic.S.SerreUniformityConstants
import P.Arithmetic.L.LatticeMultiplierAndLevelBound
import P.AdditionalResults.L.LargePrimeEllipticTorsionGaloisImage

namespace ArithmeticCore.EllipticCurves.UniformityBounds

open ArithmeticResults ArithmeticResults.DegreeTheory ArithmeticCore.EllipticCurves.LevelEstimates Module NumberField

theorem double_exp_sum_le {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 10 ≤ a) (h4 : 4 ≤ a) :
    1000 * 2 ^ 2 ^ a + (2 ^ 2 ^ b) ^ 600 + 20 ≤ 2 ^ 2 ^ c := by
  have h1 : (2 ^ 2 ^ b) ^ 600 ≤ 2 ^ 2 ^ a := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos hb))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (by norm_num)
  have h2 : 2 ^ 2 ^ 4 ≤ 2 ^ 2 ^ a := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h4)
  have h3 : 2 ^ 2 ^ a * 2 ^ 2 ^ a ≤ 2 ^ 2 ^ c := by
    rw [← pow_add, ← mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ha)
  have h5 := Nat.mul_le_mul_right (2 ^ 2 ^ a) h2
  omega

theorem imported_degree_bound_add_twenty_le {d : ℕ} (hd : 1 ≤ d) :
    importedDegreeBound levelExponentBound d + 20 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  have h1 : 6 * (60 * d ^ 2) = 360 * d ^ 2 := by ring
  have h2 : 2 ^ (d + 2) ≤ 2 ^ (360 * d ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : 0 < 2 ^ d := Nat.two_pow_pos d
  unfold importedDegreeBound levelExponentBound doubleExponentialConstant
  rw [h1]
  rw [pow_add] at h2
  refine double_exp_sum_le ?_ (by omega) (by omega)
  rw [pow_add]
  omega

theorem strong_uniformity_of_imported_bound (h : serreUniformityStatement (importedDegreeBound levelExponentBound)) :
    largePrimeTorsionGaloisImage := by
  intro F _ _ W p hΔ hcSpec2 hp hB
  have hlt := (imported_degree_bound_add_twenty_le finrank_pos).trans_lt hB
  by_cases hD : (p : ℤ) ∣ discr F
  · obtain ⟨e, he, hg⟩ := h F W p hΔ hcSpec2 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
    exact ⟨e, he, fun g hDetAux4 => hg ⟨g, hDetAux4.resolve_right (not_not.2 hD)⟩⟩
  · obtain ⟨e, he, hg⟩ := full_image_bound_of_uniformity h F W p hΔ hcSpec2 hp hlt hD
    exact ⟨e, he, fun g _ => hg g⟩

theorem uniform_degree_bound_of_level_estimate
    (h : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N m : ℕ),
      finrank ℚ K ≤ m → NoComplexMultiplication W → CyclicIsogenyBounds.HasStableCyclicSubgroup W N → (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 *
        (2 * 180 * (CyclicIsogenyBounds.stripRegion (levelConstant (6 * m)) 1 (finrank ℚ K) :
            ℝ) ^ (CyclicIsogenyBounds.k1_2 + 2)) ^ (2 * 180 : ℝ)) :
    stableCyclicTorsionBound levelExponentBound := by
  intro F _ _ W T m hΔ hcSpec2 hm hT
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have h1 := h F W (addOrderOf T) m hm hcSpec2 ⟨T, rfl, hT⟩
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (level_constant_le_bound hm)
  generalize CyclicIsogenyBounds.k1_2 + 2 = k at h1 ⊢
  exact_mod_cast h1

end ArithmeticCore.EllipticCurves.UniformityBounds
