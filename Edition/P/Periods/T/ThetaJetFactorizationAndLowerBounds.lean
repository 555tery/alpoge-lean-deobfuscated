/- Reading edition
Factors theta values and first jet determinants through a common exponential multiplier
and proves an exponential lower bound for a suitable determinant.
-/

import P.Periods.T.ThetaSeriesDirectionalDerivatives
import P.Periods.E.ExplicitThetaReductionParameters

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g N : ℕ}

private theorem theta_term_shift_eq {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (a b : V (Fin g)) (l : Fin g → ℤ) :
    ex (2 * (characteristicShift b l ⬝ᵥ remaining_condition Ω a)) * term Ω b l =
      ex (-(hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) * ex (sym b a) * term Ω (a + b) l := by
  rw [mul_assoc, theta_term_translate h.1, ← mul_assoc, ← ex_add2, neg_add_cancel, ex_zero2, one_mul]

private theorem thetaJetEntry_constant_eq {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (a : V (Fin g)) (b : LayeredIndex (Fin g) N) :
    thetaJetEntry N (Ω, remaining_condition Ω a) (.inr b) (.inl (.inl true)) =
      ex (-(hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) * thetaCharacteristicPhase b * eventual_base_mem N Ω a b none := by
  simp only [right_jet_eq_weighted_theta_sum (P := (Ω, remaining_condition Ω a)) h, Pi.smul_apply, smul_eq_mul, weightedThetaSeries4, thetaJetWeight, theta_term_shift_eq h, eventual_base_mem,
    of_apply, jet_eq_truncatedFamily_split, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem thetaJetEntry_partial_eq {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (a : V (Fin g)) (b : LayeredIndex (Fin g) N)
    (j : Fin g) : thetaJetEntry N (Ω, remaining_condition Ω a) (.inr b) (.inl (.inr j)) =
      ex (-(hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) * thetaCharacteristicPhase b * (eventual_base_mem N Ω a b (some j) - a.1 j * eventual_base_mem N Ω a b none) := by
  have e : ∑' l, characteristicShift (point2 b) l j * term Ω (a + point2 b) l =
      jets Ω (a + point2 b) (some j) - a.1 j * jets Ω (a + point2 b) none := by
    rw [jet_eq_truncatedFamily_split, jet_eq_truncatedFamily_split, ← tsum_mul_left, ← (summable_jet_term h.2 _ _).of_norm.tsum_sub
      ((summable_jet_term h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [characteristicShift, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [right_jet_eq_weighted_theta_sum (P := (Ω, remaining_condition Ω a)) h, Pi.smul_apply, smul_eq_mul, weightedThetaSeries4, thetaJetWeight, theta_term_shift_eq h, eventual_base_mem,
    of_apply, ite_true, mul_left_comm (characteristicShift _ _ _), tsum_mul_left, e]
  ring

theorem exists_theta_shift_factor {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (a : V (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : LayeredIndex (Fin g) N, thetaSeries N Ω (remaining_condition Ω a) b = d * thetaCharacteristicPhase b * trivialAbelianVariety N Ω a b) ∧
      ∀ f, thetaFibreDeterminant N f (Ω, remaining_condition Ω a) = d ^ (g + 1) * (∏ i, thetaCharacteristicPhase (f i)) * tangent2 N Ω a f := by
  refine ⟨ex (-(hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [norm_ex, remaining_condition, dotProduct_add, complexify_dotProduct, neg_im, add_im, ofReal_im, add_zero, im_complexify_dotProduct,
      im_mulVec_complexify, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact thetaJetEntry_constant_eq h a b
  · rw [thetaFibreDeterminant, tangent2, show ex (-(hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) ^ (g + 1) * ∏ i, thetaCharacteristicPhase (f i) =
      ∏ i, ex (-(hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) * thetaCharacteristicPhase (f i) by simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j => -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [trivialAbelianVariety] using thetaJetEntry_constant_eq h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, thetaJetEntry_partial_eq h]
      ring

theorem exists_fibre_det_exp_lower_bound (hN : 2 * reductionConstant g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : ThetaEvaluationPoint g, IsSiegelReduced3 P.1 →
      ∃ f, c * Real.exp (-(r * imaginaryTrace2 P.1)) ≤ ‖thetaFibreDeterminant N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < reductionConstant g := by
    unfold reductionConstant
    positivity
  have hN' : 2 * (reductionConstant g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (theta_level_error_lt_factorial_bound g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.siegelProof.exists_differential_equiv_rat
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := exists_theta_shift_factor (N := N) hP.siegelProof a
  obtain ⟨f, hf⟩ := hP.jetDeterminant_lower_bound (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖thetaFibreDeterminant N f P‖ = ‖d‖ ^ (g + 1) * ‖jetDeterminant P.1 fun i => a + point2 (f i)‖ := by
    have e₁ : tangent2 N P.1 a f = (∏ i, ex (sym (point2 (f i)) a)) * jetDeterminant P.1 fun i => a + point2 (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, remaining_condition P.1 a) by rw [← hE, ha], hd, e₁]
    simp [thetaCharacteristicPhase, complexify_dotProduct, norm_ex]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow, e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁)) (by positivity))

end PeriodLatticeRealization
