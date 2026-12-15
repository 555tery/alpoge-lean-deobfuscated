/- Reading edition
Shows the recursive projective levels start above L, increase monotonically, and stay
below explicit powers of A times L, given that A dominates the third endpoint cut weight.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly.SubstMap

namespace ExtensionLevelGrowth

theorem cut_weight_one_add_three_le {a A : ℕ} (hA : endpointCutWeight a 3 ≤ A) : endpointCutWeight a 1 + 3 ≤ A := by
  have hc : 1000 ≤ endpointCutWeight a 1 := by
    unfold endpointCutWeight
    simp only [pow_one]
    omega
  have h3 : endpointCutWeight a 3 = endpointCutWeight a 1 ^ 3 := by
    unfold endpointCutWeight
    rw [pow_one]
  have hIneq2 : endpointCutWeight a 1 + 3 ≤ endpointCutWeight a 1 ^ 3 := by
    rw [show endpointCutWeight a 1 ^ 3 = endpointCutWeight a 1 * endpointCutWeight a 1 * endpointCutWeight a 1 by ring]
    nlinarith [Nat.mul_le_mul hc hc]
  omega

theorem level_ge_and_level_mono {a A L : ℕ} (hA : 1 ≤ A) :
    ∀ i, L ≤ importedProjectiveLevelBound a A L i ∧ importedProjectiveLevelBound a A L i ≤ importedProjectiveLevelBound a A L (i + 1) := by
  intro i
  have step : ∀ j, importedProjectiveLevelBound a A L j ≤ importedProjectiveLevelBound a A L (j + 1) := by
    intro j
    show importedProjectiveLevelBound a A L j ≤ A * (importedProjectiveLevelBound a A L j + endpointCutWeight a 1) + 2
    nlinarith
  refine ⟨?_, step i⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (step i)

theorem level_add_cut_weight_le_pow {a A L : ℕ} (hA : endpointCutWeight a 3 ≤ A) (hL : 0 < L) :
    ∀ i, importedProjectiveLevelBound a A L i + endpointCutWeight a 1 ≤ A ^ (2 * i + 1) * L := by
  have h3 := cut_weight_one_add_three_le hA
  intro i
  induction i with
  | zero =>
    show L + endpointCutWeight a 1 ≤ A ^ (2 * 0 + 1) * L
    rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
    nlinarith
  | succ i ih =>
    show A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1) + 2 + endpointCutWeight a 1 ≤ A ^ (2 * (i + 1) + 1) * L
    have hB : 1 ≤ A ^ (2 * i + 2) * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    have e1 : A * (A ^ (2 * i + 1) * L) = A ^ (2 * i + 2) * L := by ring
    have e2 : A ^ (2 * (i + 1) + 1) * L = A * (A ^ (2 * i + 2) * L) := by ring
    have hmul : A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1) ≤ A * (A ^ (2 * i + 1) * L) :=
      Nat.mul_le_mul_left A ih
    rw [e2]
    rw [e1] at hmul
    nlinarith

end ExtensionLevelGrowth

theorem levelBound4 : ExtensionLevelGrowth := by
  intro a A L i hA hL
  have h1 : 1 ≤ A := by have := ExtensionLevelGrowth.cut_weight_one_add_three_le hA; omega
  exact ⟨(ExtensionLevelGrowth.level_ge_and_level_mono h1 i).1, (ExtensionLevelGrowth.level_ge_and_level_mono h1 i).2, ExtensionLevelGrowth.level_add_cut_weight_le_pow hA hL i⟩

end ArithmeticCore.V.AtlasAssembly.SubstMap
