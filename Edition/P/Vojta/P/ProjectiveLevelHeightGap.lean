/- Reading edition
Proves a recursive identity for scaled projective levels and an explicit power bound, then
combines them to show the scaled level plus a small offset stays below A^(2n+2)·L.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly.SubstMap

namespace TerminalExtensionLevelBound

private theorem two_cut_weight_add_three_le {a A : ℕ} (hA : endpointCutWeight a 3 ≤ A) : 2 * endpointCutWeight a 1 + 3 ≤ A := by
  have hc : 1000 ≤ endpointCutWeight a 1 := by simp only [endpointCutWeight, pow_one]; omega
  have h3 : endpointCutWeight a 3 = endpointCutWeight a 1 * endpointCutWeight a 1 * endpointCutWeight a 1 := by simp only [endpointCutWeight]; ring
  rw [h3] at hA
  have h4 : 3 * endpointCutWeight a 1 ≤ endpointCutWeight a 1 * endpointCutWeight a 1 := Nat.mul_le_mul_right _ (by omega)
  have h5 : endpointCutWeight a 1 * endpointCutWeight a 1 ≤ endpointCutWeight a 1 * endpointCutWeight a 1 * endpointCutWeight a 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem scaled_level_succ_eq (a A L i : ℕ) :
    A * (importedProjectiveLevelBound a A L (i + 1) + endpointCutWeight a 1) = A * (A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1)) + A * (endpointCutWeight a 1 + 2) := by
  simp only [importedProjectiveLevelBound]
  ring

private theorem bound {a A L : ℕ} (hA : 2 * endpointCutWeight a 1 + 3 ≤ A) (hL : 0 < L) (i : ℕ) :
    A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1) + A * (endpointCutWeight a 1 + 2) ≤ A ^ (2 * i + 2) * L := by
  induction i with
  | zero =>
    simp only [importedProjectiveLevelBound, Nat.mul_zero, Nat.zero_add, pow_two]
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have : (2 * endpointCutWeight a 1 + 3) * L ≤ A * L := Nat.mul_le_mul_right L hA
    nlinarith
  | succ i ih =>
    rw [scaled_level_succ_eq]
    have hA2 : 2 ≤ A := by omega
    set z := A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1)
    set B := A * (endpointCutWeight a 1 + 2)
    have h1 : A * z + B + B ≤ A * (z + B) := by nlinarith
    have h2 : A * (z + B) ≤ A * (A ^ (2 * i + 2) * L) := Nat.mul_le_mul_left A ih
    have h3 : A * (A ^ (2 * i + 2) * L) ≤ A ^ (2 * (i + 1) + 2) * L := by
      have e : A ^ (2 * (i + 1) + 2) * L = A * A * (A ^ (2 * i + 2) * L) := by ring
      rw [e, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

end TerminalExtensionLevelBound

theorem projective_level_height_gap : TerminalExtensionLevelBound := by
  intro a A L n hA hL hn
  have hA' := TerminalExtensionLevelBound.two_cut_weight_add_three_le hA
  have hb := TerminalExtensionLevelBound.bound hA' hL n
  have hc : n + 1 ≤ endpointCutWeight a 1 := by
    simp only [endpointCutWeight, pow_one]
    omega
  have : endpointCutWeight a 1 + 2 ≤ A * (endpointCutWeight a 1 + 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end ArithmeticCore.V.AtlasAssembly.SubstMap
