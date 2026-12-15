/- Reading edition
Bounds the auxiliary parameter and enlarged level to transfer admissible specialization
data and derive a short relation estimate for specialized values and derivative rows.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open MvPolynomial NumberField Module Matrix Height ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly
open Fintype (card)

private theorem transfer_bound_eq_two_pow (a β : ℕ) :
    towerBudget a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [towerBudget, elimSizeBound, baseBudget, Nat.log_pow (by norm_num), ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = E
  exact congrArg (2 ^ ·) (by ring)

private theorem short_factor_le_two_pow (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ 2 ^ (β + 6 * a + 6) := by
  have ht : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h1 : a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : a ^ 2 + 4 ≤ 4 * (2 ^ a) ^ 2 := by nlinarith
  have h3 : (a ^ 2 + 4) ^ 2 ≤ (4 * (2 ^ a) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  have he : 2 ^ (β + 6 * a + 6) = 2 ^ (β + 2) * (2 ^ a) ^ 2 * (4 * (2 ^ a) ^ 2) ^ 2 := by
    rw [show β + 6 * a + 6 = (β + 2) + 2 * a + (4 + 4 * a) by ring, pow_add, pow_add]
    ring
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h3

private theorem short_factor_le_parameter (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ towerBudget a β := by
  refine (short_factor_le_two_pow a β).trans ?_
  rw [transfer_bound_eq_two_pow]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set E := (a + 11) ^ 163 * (β + 1)
  have h1 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  have h2 : a + β + 11 ≤ E := by
    have : (a + 11) * (β + 1) ≤ E := Nat.mul_le_mul h1 le_rfl
    nlinarith
  omega

private theorem twice_enlarged_level_le_weight_mul (A L : ℕ) (hL : 0 < L) : L + endpointCutWeight A 1 + endpointCutWeight A 1 ≤ endpointCutWeight A 9 * L := by
  unfold endpointCutWeight
  set c := 1000 * (A + 1)
  have hc : 1000 ≤ c := by omega
  have hThreeLe : 3 ≤ c ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c |>.trans' hc)
  have hPowNine : c ^ 9 = c * c ^ 8 := by ring
  rw [pow_one, hPowNine]
  have : c * 3 ≤ c * c ^ 8 := Nat.mul_le_mul le_rfl hThreeLe
  nlinarith

private theorem admissible_at_enlarged_level (hR : GermBasicProperties) (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ)
    (hD : 𝒢.StronglyAdmissible (towerBudget a β) X L (depth a β * L) J) :
    𝒢.StronglyAdmissible (towerBudget a β) X (L + endpointCutWeight (towerBudget a β) 1 + endpointCutWeight (towerBudget a β) 1)
      (convolveMatrix (a ^ 2 + 1) (towerBudget a β) * (L + endpointCutWeight (towerBudget a β) 1 + endpointCutWeight (towerBudget a β) 1)) J := by
  have ⟨hs, hALeL3, hL, _⟩ := hD
  refine ((hR ℚ 𝒢 (towerBudget a β) X L).2.2.2.2.2.2 _ J hD).2 _ _ _ hs (by omega) (by omega) |>.1 ?_
  unfold depth
  calc convolveMatrix (a ^ 2 + 1) (towerBudget a β) * (L + endpointCutWeight (towerBudget a β) 1 + endpointCutWeight (towerBudget a β) 1)
      ≤ convolveMatrix (a ^ 2 + 1) (towerBudget a β) * (endpointCutWeight (towerBudget a β) 9 * L) :=
        Nat.mul_le_mul le_rfl (twice_enlarged_level_le_weight_mul _ L hL)
    _ = endpointCutWeight (towerBudget a β) 9 * convolveMatrix (a ^ 2 + 1) (towerBudget a β) * L := by ring

theorem short_relation_of_specialization : RecursiveStepGapBound := by
  intro hR hF 𝒢 a β X L N J f₀ ha hs hD hHypA hHypB
  have hk := short_factor_le_parameter a β
  have hBoundPos : 0 < 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 := by positivity
  have h := hF 𝒢 (a ^ 2) (towerBudget a β) (2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2) X
    (L + endpointCutWeight (towerBudget a β) 1 + endpointCutWeight (towerBudget a β) 1) J (Fin N) f₀ hs hBoundPos hk (admissible_at_enlarged_level hR 𝒢 a β X L J hD)
    hHypA hHypB
  convert h using 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  field_simp

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
