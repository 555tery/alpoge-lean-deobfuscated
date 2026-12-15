/- Reading edition
Analyses an iterated doubly exponential growth sequence driven by projective levels,
proving a lower bound and an explicit tower-type upper bound, then combines them into the
ratio bound.
-/

module

public import P.Vojta.R.RationalExtensionEliminationStatements

public section

namespace ArithmeticCore.V.AtlasAssembly.SubstMap

namespace RatioConstraintReduction

theorem four_mul_pow_le_pow_two_pow {M z D e t : ℕ} (hM : 2 ≤ M) (hz : z ≤ M ^ 2 ^ e) (hD : D ≤ 2 ^ 2 ^ t) :
    4 * z ^ D ≤ M ^ 2 ^ (e + 2 ^ t + 1) := by
  have hM1 : 1 ≤ M := by omega
  have h4 : 4 ≤ M ^ 2 := by nlinarith
  have hDV : z ^ D ≤ M ^ 2 ^ (e + 2 ^ t) :=
    calc z ^ D ≤ (M ^ 2 ^ e) ^ D := Nat.pow_le_pow_left hz D
      _ = M ^ (2 ^ e * D) := (pow_mul M _ _).symm
      _ ≤ M ^ (2 ^ e * 2 ^ 2 ^ t) := Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_left _ hD)
      _ = M ^ 2 ^ (e + 2 ^ t) := by rw [pow_add]
  have htwo : 2 ≤ 2 ^ (e + 2 ^ t) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (e + 2 ^ t) := Nat.pow_le_pow_right two_pos (by have := Nat.two_pow_pos t; omega)
  have hPowBound39 : 2 + 2 ^ (e + 2 ^ t) ≤ 2 ^ (e + 2 ^ t + 1) := by rw [pow_succ]; omega
  calc 4 * z ^ D ≤ M ^ 2 * M ^ 2 ^ (e + 2 ^ t) := Nat.mul_le_mul h4 hDV
    _ = M ^ (2 + 2 ^ (e + 2 ^ t)) := (pow_add M _ _).symm
    _ ≤ M ^ 2 ^ (e + 2 ^ t + 1) := Nat.pow_le_pow_right hM1 hPowBound39

theorem importedProjectiveLevelBound_mono (rescaledSupportFiber : ExtensionLevelGrowth) {a A L : ℕ} (hA : endpointCutWeight a 3 ≤ A) (hL : 0 < L) {i j : ℕ} (hij : i ≤ j) :
    importedProjectiveLevelBound a A L i ≤ importedProjectiveLevelBound a A L j :=
  monotone_nat_of_le_succ (fun k => (rescaledSupportFiber a A L k hA hL).2.1) hij

theorem succ_le_growthIterate (a A L m n : ℕ) : ∀ k, m + 1 ≤ backwardMultiplicityBound a A L m n k
  | 0 => le_rfl
  | k + 1 => by
    have ih := succ_le_growthIterate a A L m n k
    have hs : size (A * (importedProjectiveLevelBound a A L (n - k) + endpointCutWeight a 1)) ≠ 0 := by unfold size; positivity
    rw [backwardMultiplicityBound]
    calc m + 1 ≤ backwardMultiplicityBound a A L m n k + 2 := by omega
      _ ≤ (backwardMultiplicityBound a A L m n k + 2) ^ size (A * (importedProjectiveLevelBound a A L (n - k) + endpointCutWeight a 1)) := Nat.le_self_pow hs _
      _ ≤ 2 * (backwardMultiplicityBound a A L m n k + 2) ^ size (A * (importedProjectiveLevelBound a A L (n - k) + endpointCutWeight a 1)) :=
        Nat.le_mul_of_pos_left _ two_pos

theorem growthIterate_add_two_le {a A L m n t : ℕ}
    (hD : ∀ k ≤ n, size (A * (importedProjectiveLevelBound a A L k + endpointCutWeight a 1)) ≤ 2 ^ 2 ^ t) :
    ∀ k ≤ n, backwardMultiplicityBound a A L m n k + 2 ≤ (m + 2) ^ 2 ^ (1 + k * (2 ^ t + 1))
  | 0, _ => by
    simp only [backwardMultiplicityBound, zero_mul, add_zero, pow_one]
    nlinarith
  | k + 1, hk => by
    have ih := growthIterate_add_two_le (m := m) hD k (by omega)
    have key := four_mul_pow_le_pow_two_pow (M := m + 2) (by omega) ih (hD (n - k) (by omega))
    have hpos : 1 ≤ (backwardMultiplicityBound a A L m n k + 2) ^ size (A * (importedProjectiveLevelBound a A L (n - k) + endpointCutWeight a 1)) :=
      Nat.one_le_pow _ _ (by omega)
    have hsum : 1 + k * (2 ^ t + 1) + 2 ^ t + 1 = 1 + (k + 1) * (2 ^ t + 1) := by ring
    rw [backwardMultiplicityBound, ← hsum]
    calc 2 * (backwardMultiplicityBound a A L m n k + 2) ^ size (A * (importedProjectiveLevelBound a A L (n - k) + endpointCutWeight a 1)) + 2
        ≤ 4 * (backwardMultiplicityBound a A L m n k + 2) ^ size (A * (importedProjectiveLevelBound a A L (n - k) + endpointCutWeight a 1)) := by linarith
      _ ≤ _ := key

end RatioConstraintReduction

open RatioConstraintReduction in
theorem ratioConstraints : RatioConstraintReduction := by
  intro rescaledSupportFiber hLAux3 a A L m n X J hA hL hX hn hIndexJ i hi
  have hGapLe := hLAux3 a A L n hA hL hn
  have hsize : ∀ k ≤ n, size (A * (importedProjectiveLevelBound a A L k + endpointCutWeight a 1)) ≤ 2 ^ 2 ^ (A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1)) :=
    fun k hk => by
      unfold size
      exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (importedProjectiveLevelBound_mono rescaledSupportFiber hA hL hk) _)))
  have hc : 0 < endpointCutWeight a 1 := by unfold endpointCutWeight; positivity
  have hLogBound5 : a + 2 ≤ endpointCutWeight a 3 := by
    have : 1000 * (a + 1) ≤ endpointCutWeight a 3 := Nat.le_self_pow (by norm_num) _
    omega
  have hALe5 : A ≤ A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1) := Nat.le_mul_of_pos_right A (by omega)
  have hℓ : n + 2 ≤ 2 ^ (A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1)) := by
    have := Nat.lt_two_pow_self (n := A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1))
    omega
  have hPowBound39 : 1 + (n - i + 1) * (2 ^ (A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1)) + 1) ≤ 2 ^ (A ^ (2 * n + 2) * L) := by
    have h1 : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self (n := n + 1)
    have h2 : n - i + 1 ≤ n + 1 := by omega
    calc 1 + (n - i + 1) * (2 ^ (A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1)) + 1)
        ≤ 1 + (n + 1) * (2 ^ (A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1)) + 1) := by gcongr
      _ ≤ (n + 2) * 2 ^ (A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1)) := by nlinarith
      _ ≤ 2 ^ (n + 1) * 2 ^ (A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1) + n + 1) := by ring
      _ ≤ 2 ^ (A ^ (2 * n + 2) * L) := Nat.pow_le_pow_right two_pos hGapLe
  have hLow4 := succ_le_growthIterate a A L m n (n - i)
  refine ⟨by unfold ratio_const_of_sq_eq; omega, by unfold ratio_const_of_sq_eq; omega, ?_, ?_⟩
  · have hr := growthIterate_add_two_le (m := m) hsize (n - i) (by omega)
    have key := four_mul_pow_le_pow_two_pow (M := m + 2) (by omega) hr (hsize i hi)
    have hN : 4 * (ratio_const_of_sq_eq a A L m n i + 2) ^ size (A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1)) ≤
        (m + 2) ^ size (A ^ (2 * n + 2) * L) := by
      refine key.trans (Nat.pow_le_pow_right (by omega) ?_)
      unfold size
      refine Nat.pow_le_pow_right two_pos (le_trans (le_of_eq ?_) hPowBound39)
      ring
    have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc _ ≤ ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hLogXNonneg
      _ ≤ J := hIndexJ
  · intro hBounds2
    have hk : n - i = n - (i + 1) + 1 := by omega
    have hkBound6 : n - (n - (i + 1)) = i + 1 := by omega
    unfold ratio_const_of_sq_eq
    rw [hk, backwardMultiplicityBound, hkBound6]

end ArithmeticCore.V.AtlasAssembly.SubstMap
