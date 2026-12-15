/- Reading edition
Bounds enlarged levels using the ninth endpoint weight and combines these inequalities
with admissible specialization properties to prepare the required germ estimates.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open ArithmeticCore.V.AtlasAssembly

namespace SpecializationReadiness

theorem add_endpoint_weights_le_ninth (A k : ℕ) (hk : k ≤ 6) : 1 + endpointCutWeight A 1 + endpointCutWeight A k ≤ endpointCutWeight A 9 := by
  unfold endpointCutWeight
  have hB : 2 ≤ 1000 * (A + 1) := by omega
  generalize 1000 * (A + 1) = B at hB ⊢
  have h1 : B ^ 1 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk' : B ^ k ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) hk
  have h3 : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have hOneLeBPowSix : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hBPowNineEq : B ^ 9 = B ^ 6 * B ^ 3 := by ring
  have hBPowMulLe : B ^ 6 * 2 ^ 3 ≤ B ^ 6 * B ^ 3 := Nat.mul_le_mul_left _ h3
  omega

theorem enlarged_level_le_ninth_mul (A k L m : ℕ) (hk : k ≤ 6) (hL : 0 < L) (hm : 0 < m) :
    L + endpointCutWeight A 1 + endpointCutWeight A k ≤ endpointCutWeight A 9 * m * L := by
  have hc := add_endpoint_weights_le_ninth A k hk
  calc L + endpointCutWeight A 1 + endpointCutWeight A k ≤ (1 + endpointCutWeight A 1 + endpointCutWeight A k) * L := by nlinarith
    _ ≤ endpointCutWeight A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ endpointCutWeight A 9 * m * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right    _ hm)

end SpecializationReadiness

open SpecializationReadiness in
theorem specialization_ready_of_admissible : SpecializationReadiness := by
  intro hR hM 𝒢 a β X L J _ hD
  have hRStep := (hR ℚ 𝒢 (towerBudget a β) X L).2.2.2.2.2.2 (depth a β * L) J hD
  obtain ⟨hs, hDProp, hL, -⟩ := hD
  have hm : 0 < convolveMatrix (a ^ 2 + 1) (towerBudget a β) :=
    ((hM.1 (a ^ 2 + 1) (a ^ 2 + 1) (towerBudget a β) (towerBudget a β) le_rfl le_rfl).2.2.2.2).1
  obtain ⟨-, hStepProp, -⟩ := hRStep.2 (towerBudget a β) (L + endpointCutWeight (towerBudget a β) 1) 0 hs (by omega) (by omega)
  have hk (k : ℕ) (hk : k ≤ 6) : L + endpointCutWeight (towerBudget a β) 1 + endpointCutWeight (towerBudget a β) k ≤ depth a β * L := by
    unfold depth
    exact enlarged_level_le_ninth_mul _ k L _ hk hL hm
  exact ⟨hStepProp 6 (hk 6 le_rfl), hStepProp 2 (hk 2 (by norm_num))⟩

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
