/- Reading edition
Bounds lifted index cardinalities, combines component estimates for the lifted polynomial
system, and transfers a uniform bound through the prescribed transformation.
-/

import P.Arithmetic.T.TowerBoundReductionStatements
import P.Arithmetic.P.PositiveHomogeneityAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.TowerConstants2
open E AuxiliaryTheory MvPolynomial
open E.PositivelyHomogeneous

theorem extended_index_and_relation_card_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n) (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (ExtendedIndex2 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (RelationIndex κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ hSecondCoord k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have hKSqLeKEighth : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have hALeSq : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have hASqLe : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hCardLeSq : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have hOneLeKPow : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [hSecondCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem assemble_lifted_polynomial_estimate : WittVanishingDescent :=
  derive_from_stage_transfer_and_descent (stage_homogenization_transfer homogenization_laws substitution_laws
      (derive_relation_product_transfer homogenization_laws substitution_laws inverse_pow_coeff_bounds
      wittMul_support_weights witt_relation_coeff_identities homogeneous_witt_relation_coeffs)
    (constraint_reduction_assembly homogenization_laws substitution_laws relation_lift_membership)
        slot_bezout_identity relation_lift_membership stage_homogenization_parameter_bounds) hHeightPos3

theorem prime_selection_of_coordinate_vanishing : PrimeSelectionOfCoordinateVanishing := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  show PrimeSelectionBound ι κ φ n s k (constantH2 (F (6 * a ^ 2)) k) (constantH2 (F (6 * a ^ 2)) k)
  set seqF : ℕ → ℕ := F (6 * a ^ 2)
  have hIotaLe := hι.trans hak
  have hKappaLe := hκ.trans hak
  have hPhiLe := hφ.trans hak
  have hnk := hna.trans hak
  have hsk := hs.trans hak
  obtain ⟨hι', hκ', hφ', hn', hs', hsBound⟩ := extended_index_and_relation_card_bounds (κ := κ) hι hκ hφ hn hna hs hak
  obtain ⟨-, -, -, -, -, hSizeLe, hCostLe⟩ := cardinality_bounds ι κ φ n s k hIotaLe hKappaLe hPhiLe hn hnk hsk
  intro J z ρ u g τ γ M hJPos2 hz hρ hu hM hLeJ
  have hH : ConstantTuple2.arithmeticHypotheses s k (constantH2 seqF k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by have := Nat.one_le_pow 8 k hCostLe; omega)
  have hCardSuccLe : seqF (hSecondCoord k) + 1 ≤ constantH2 seqF k := by
    unfold constantH2 hSecondCoord
    calc seqF (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (seqF (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (seqF (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (seqF (hSecondCoord k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := hJPos2
  have hJPos : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hCardSuccLe) hJPos2
  have hCardLeMulJ : ((seqF (hSecondCoord k) : ℕ) : ℝ) ≤ weightDenominator k * J := by
    have h1 : ((seqF (hSecondCoord k) : ℕ) : ℝ) ≤ (constantH2 seqF k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans hCardSuccLe
    have h2 : (1 : ℝ) ≤ weightDenominator k := by exact_mod_cast (show 1 ≤ weightDenominator k by unfold weightDenominator; omega)
    exact h1.trans (hJPos2.trans (le_mul_of_one_le_left hJPos.le h2))
  obtain ⟨hτ', hRhoBound, hMBound, hFinal⟩ :=
    height_transfer_bounds ι κ φ n s k hIotaLe hKappaLe hPhiLe hn hnk hsk (constantH2 seqF k) J z ρ u g τ γ M hJPos hH hM hLeJ
  obtain ⟨q, hq, hqBound, hqMap, hqSpec⟩ := hF (ExtendedIndex2 ι φ s) (RelationIndex κ φ s) φ n s (6 * a ^ 2)
      (hSecondCoord k) hι' hκ' hφ' hn hn' hs'
    hsBound (weightDenominator k * J) (stageChoice s) (fun j f => eval z (u j f)) g (variableWeights n k τ u)
        (levelWeight3 k γ) (M' s z u M) hCardLeMulJ hτ' hRhoBound hMBound hFinal
  obtain ⟨hrel, hRelSpec⟩ := relation_polys_bound_and_vanishing ι κ φ n s k hIotaLe hKappaLe hPhiLe hn hnk hsk
      (constantH2 seqF k) (seqF (hSecondCoord k)) J z ρ
    u g τ γ q hJ' hCardSuccLe hH hq hqMap
  obtain ⟨p, hp, hPSpec, hkp, hVanish⟩ := hqSpec (y' n k q J z u) (e' n k q J τ z u) (relationPolys n k τ ρ u)
    (extended_coordinate_height_bounds ι κ φ n s k hIotaLe hKappaLe hPhiLe hn hnk hsk (constantH2 seqF k)
        (seqF (hSecondCoord k)) J z ρ u g τ γ q hJ' hCardSuccLe hH hq hqMap) hrel hRelSpec
  refine ⟨p, hp, fun hd => hPSpec (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans hSizeLe hkp, ?_⟩
  exact assemble_lifted_polynomial_estimate ι κ φ n s k hIotaLe hKappaLe hPhiLe hn hnk hsk (constantH2 seqF k) J z ρ u g τ γ q hJPos hH p
    (fun h => hPSpec (Dvd.dvd.mul_right h _)) hVanish

end ArithmeticCore.TowerConstants2
