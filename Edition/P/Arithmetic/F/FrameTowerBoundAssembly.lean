/- Reading edition
Proves an elementary inequality between doubled linear terms and iterated powers of two,
used to combine local frame estimates into the tower-sized tangent minor height bound.
-/

import P.Vojta.R.RationalHeightGapGrowthEstimates
import P.Arithmetic.P.PointBoundStageStatements

noncomputable section
namespace ArithmeticCore.PointBounds2
open MvPolynomial NumberField Module Height ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses.rationalHeightGapBound ArithmeticCore.NumberFields
open ArithmeticCore.NumberFields.Constants2
open StatementData (ht expTower)
open Fintype (card)

private theorem two_mul_le_tower_exponent {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (hDataZ : 4 ≤ Z) :
    2 * c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have h₁ : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  rw [show Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z from pow_succ Z _]
  generalize Z ^ (2 * (g + 1) + 2) = A at h₁
  have h₂ : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * c * (1 + 2 ^ A) ≤ 2 * 2 ^ Z * (2 * 2 ^ A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hc.trans Nat.lt_two_pow_self.le)) (by omega)
    _ = 2 ^ (Z + A + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (le_trans (by omega) (Nat.mul_le_mul_left A hDataZ))

theorem point_bounds_main : ExceptionalSplitStatement := by
  intro transferCost hEstimates hSumAux hQuot hWittDegree hAnalytic hReductionInput hSumMul hParameterBound g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx
  beta_reduce
  have hE : 2 ^ (((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      expTower 3 (10 ^ 15 * (g + 1) ^ 5) := hSumMul g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨hEstimateLeft, hEstimateRight⟩ := scaled_iterate_le_growth_and_four_le hEstimates _ g hga
  have hcs : card σ + card ν ≤ g := Fintype.card_sum.ge.trans hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  have hIterateNine : ForwardStep (2 ^ (20000 * (g + 1) ^ 4 + 1)) _ (baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] :=
    ⟨(hEstimates _).1, fun _ => le_rfl⟩
  have hFamily := fun β => hQuot _ _ _ hIterateNine _ F (σ ⊕ ν) x _
    ((hWittDegree _ _ _ hIterateNine (2 ^ 2 ^ g) σ ν F ρ x v (hcard.trans hg0) hρ hx).2.2 β)
  have hApply7 := fun ρ' x' v' hRhoLeLam => hParameterBound (2 ^ (20000 * (g + 1) ^ 4 + 1)) F σ (card ν + 1) (g + 1) (g + 1) (2 ^ g)
    (20000 * (g + 1) ^ 4) (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (Nat.succ_pos _) (Nat.succ_pos _) (by omega) hRhoLeLam
    (growth_factor_le_two_pow g) (growth_product_le_quartic g) le_rfl
  have hFifthPowerLe : (g + 1) ^ 5 ≤ expTower 3 (10 ^ 15 * (g + 1) ^ 5) := (Nat.le_mul_of_pos_left _ (by positivity)).trans (le_tower _ _)
  clear hIterateNine hParameterBound hSumMul
  generalize ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE hEstimateLeft hEstimateRight hApply7
  generalize (baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) = C
    at hEstimateLeft hFamily
  generalize expTower 3 (10 ^ 15 * (g + 1) ^ 5) = E at hE hFifthPowerLe ⊢
  have hTwoPowZLeE : 2 ^ Z ≤ E := (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE
  by_cases h0 : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := h0
    exact .inl (exceptional_mono (exceptional_of_zero_coord (t := x ∘ .inl) (s := s) hs) (Nat.one_le_two_pow.trans hTwoPowZLeE))
  push Not at h0
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have sum : ∀ {ι : Type} [Fintype ι] (y : ι → F), ∑ l, logHeight₁ (y l) = finrank ℚ F * ∑ l, ht (y l) := fun y => by
    simp only [ht, ← Finset.sum_div, mul_div_cancel₀ _ d0.ne']
  have hSumHeightNonneg : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun _ _ => div_nonneg (zero_le_logHeight₁ _) d0.le
  obtain ⟨hTransferCost, hTransferBound, -⟩ := (transferCost F).2 E
  have hTransfer19 := ((transferCost F).2 Z).2.2 E (Nat.lt_two_pow_self.le.trans hTwoPowZLeE)
  rw [hTransferBound, sum]
  refine or_iff_not_imp_right.2 fun hNotRight => ?_
  push Not at hNotRight
  obtain ⟨a, b, ha, hb, hlt⟩ := hNotRight
  obtain ⟨ρ', x', v', f, hRhoLeLam, hNewX, hNewV, hxl, hH, hf⟩ := hReductionInput F (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
  rw [sum, sum, mul_right_inj' d0.ne'] at hH
  obtain ⟨S, o, o', h₁, h₂, h₃⟩ := hAnalytic F σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
  refine hxl ▸ exceptional_mono (hApply7 ρ' x' v' hRhoLeLam hNewV hNewX ?_ ⟨S, o, o', h₁, le_trans ?_ h₂, h₃⟩) hTwoPowZLeE
  · rw [hH]
    refine le_of_not_gt fun small => hlt.not_ge ((hSumAux F (σ → σ ⊕ ν) σ _ _ a b).trans ?_)
    have hB : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hCardProductLeE : ((2 * (card (σ → σ ⊕ ν) * C) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤ E :=
      Nat.cast_le.2 ((two_mul_le_tower_exponent g ((Nat.mul_le_mul_right C hB).trans hEstimateLeft) hEstimateRight).trans hE)
    generalize 2 ^ Z ^ (2 * (g + 1) + 2) = B at small hCardProductLeE
    push_cast at hCardProductLeE
    have one : 1 + ∑ l, ht (x l) ≤ 2 * (1 + B) * logDegreeDiscScale E F := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add hTransferCost hTransfer19) (B.cast_nonneg (α := ℝ))]
    rw [sum]
    refine le_add_of_nonneg_of_le (mul_nonneg (one_div_nonneg.2 (add_nonneg g.cast_nonneg zero_le_one))
      (mul_nonneg d0.le hSumHeightNonneg)) (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun β _ =>
      (hFamily β).trans (mul_le_mul_of_nonneg_left one C.cast_nonneg)).trans ?_) d0.le)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hCardProductLeE (zero_le_one.trans hTransferCost)]
  · have sq : (card σ : ℝ) ^ 2 ≤ E := by
      exact_mod_cast ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hFifthPowerLe
    have := mul_le_mul_of_nonneg_left (sq.trans (le_mul_of_one_le_right E.cast_nonneg hTransferCost)) d0.le
    rw [hH, mul_sub, mul_div_cancel₀ _ d0.ne', div_eq_mul_one_div]
    push_cast
    linarith

end ArithmeticCore.PointBounds2
