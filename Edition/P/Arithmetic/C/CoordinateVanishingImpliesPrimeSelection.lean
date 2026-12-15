/- Reading edition
Proves that coordinate vanishing for enlarged index types yields prime selection with an
explicitly enlarged threshold, by extracting bounds from imported size estimates.
-/

import P.Arithmetic.P.PlaneCurveHeightBoundPipeline
import P.Arithmetic.L.LiftedTowerEstimateAssembly

noncomputable section
namespace ArithmeticCore.ControlledApproximation
open D E E.PositivelyHomogeneous MvPolynomial

theorem coordinate_vanishing_to_prime_selection : CoordinateVanishingToPrimeSelection := by
  intro ι κ φ _ _ _ n s k J₀ Q hι hκ hφ hn hnk hs hC
  obtain ⟨-, -, -, -, -, hKLe, hkBound5⟩ := cardinality_bounds ι κ φ n s k hι hκ hφ hn hnk hs
  intro J z ρ u g τ γ M hIndexJ hz hρ hu hM hLeJ
  have hH : ConstantTuple2.arithmeticHypotheses s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hX : 0 < (10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 :=
    pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hkBound5 8)) (Nat.succ_pos Q)) 2
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_right J₀ _)).trans hIndexJ
  have hJPos : (0 : ℝ) < J := (Nat.cast_pos.mpr hX).trans_le hJ'
  have hJNonneg : ((J₀ : ℕ) : ℝ) ≤ weightDenominator k * J := by
    have h1 : ((J₀ : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_left J₀ _)).trans hIndexJ
    have h2 : (1 : ℝ) ≤ weightDenominator k := by exact_mod_cast (show 1 ≤ weightDenominator k by unfold weightDenominator; omega)
    exact h1.trans (le_mul_of_one_le_left hJPos.le h2)
  obtain ⟨hτ', hLabelBound, hMBound, hBaseEq⟩ := height_transfer_bounds ι κ φ n s k hι hκ hφ hn hnk hs (Q +
      1) J z ρ u g τ γ M hJPos hH hM hLeJ
  obtain ⟨q, hq, hMBound3, hTwoLe7, imported_bound_spec⟩ := hC (weightDenominator k * J) (stageChoice s) (fun j f =>
      eval z (u j f)) g (variableWeights n k τ u) (levelWeight3 k γ)
    (M' s z u M) hJNonneg hτ' hLabelBound hMBound hBaseEq
  obtain ⟨hrel, hRelBound5⟩ := relation_polys_bound_and_vanishing ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ'
    le_rfl hH hq hTwoLe7
  obtain ⟨p, hp, hPSpec, hkp, hVanish⟩ := imported_bound_spec (y' n k q J z u) (e' n k q J τ z u) (relationPolys n k τ ρ u)
    (extended_coordinate_height_bounds ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ' le_rfl hH hq hTwoLe7) hrel hRelBound5
  refine ⟨p, hp, fun hd => hPSpec (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans hKLe hkp, ?_⟩
  exact TowerConstants2.assemble_lifted_polynomial_estimate ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ q hJPos hH p
    (fun h => hPSpec (Dvd.dvd.mul_right h _)) hVanish

end ArithmeticCore.ControlledApproximation
