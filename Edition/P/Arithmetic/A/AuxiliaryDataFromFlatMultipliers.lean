/- Reading edition
Combines flat multiplier existence with two auxiliary hypotheses to construct the required
auxiliary data for period representations.
-/

import P.Arithmetic.F.FlatnessAuxiliaryStatements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
    ArithmeticCore.NumberFields Module IsDedekindDomain

theorem auxiliary_reduction : AuxiliaryReduction := by
  intro hFE hAEstimate hDetermined2 F _ _ ι κ Φ Ψ _ n k c hn hΦ
  obtain ⟨Δ, hDiscNeZero, hDeltaMul4, hDeltaSize, hForty⟩ := hFE F n hn
  have hFortyLe : 40 ≤ c.θ := hForty.trans c.size.1
  have hThetaLe : 4 * (logHouse Δ + Real.log (3 * idealApproximationConstant F)) ≤ c.θ := hDeltaSize.trans c.size.1
  obtain ⟨y, hy, hPointwise, hIntegralZero, hThetaPos, hThetaLe11, hInfThetaLower⟩ :=
      hAEstimate F ι κ Φ Ψ n k c Δ hΦ hDiscNeZero hThetaLe hFortyLe
  have hDivEq2 : ∏ g, aeval c.z (c.Λ g) ∣ ∑ f, y f * aeval c.z (c.Λ f) :=
    Finset.dvd_sum fun f _ => dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hy f)) _
  obtain ⟨U, M, hU3, hMBound, hDeltaDvdU, hDeltaM, hM, hUProperty2, hUSub2, hLogNormLower2, hSystem4⟩ :=
    hDetermined2 F ι κ Φ Ψ n k c Δ _ hDiscNeZero hThetaPos hThetaLe hDivEq2
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hcard : Fintype.card Φ = 0 := Nat.le_zero.mp (h0 ▸ hΦ)
      haveI : IsEmpty Φ := Fintype.card_eq_zero_iff.mp hcard
      exact hThetaPos (by simp)
    · exact h0
  have hKCube : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hGapLe := c.importedHeightGapProof
  refine ⟨⟨Δ, y, U, M, ⟨hDiscNeZero, hU3, hMBound, hThetaPos⟩, ⟨hDeltaMul4, hDeltaDvdU, hDeltaM, fun f =>
      (dvd_mul_right _ _).trans (hy f)⟩,
    ⟨hDeltaSize, hFortyLe, hM, ?_, hThetaLe11⟩, hPointwise, hIntegralZero, ⟨hUProperty2, ?_⟩, hSystem4⟩⟩
  · have h1 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left (by linarith) hKCube
    nlinarith
  · have h2 : finrank ℚ F * ((10 * (k : ℝ) ^ 3 + 3) * c.θ) ≤ finrank ℚ F * logNorm2 U := by
      have h3 : 0 ≤ (finrank ℚ F : ℝ) * (c.θ - 2) := mul_nonneg hd.le (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h2 hd

end ArithmeticCore.Flat
