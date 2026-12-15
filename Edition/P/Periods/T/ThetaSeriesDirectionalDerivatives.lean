/- Reading edition
Uses uniform exponential decay to differentiate theta series in period and point
directions and identifies the resulting normalized derivatives with weighted theta sums.
-/

import P.Periods.T.ThetaJetFramesAndReducedPeriods
import P.Periods.T.TransformationLawsForThetaJets

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

private theorem uniform_exp_bound_weighted_theta_term (h : (Ω.map im).PosDef) (b : V (Fin g)) (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g → ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (characteristicShift b l)).prod * (ex (2 * (characteristicShift b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := term_bound_near_period h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := monomial_growth_bound b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖characteristicShift b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖ex (2 * (characteristicShift b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i, |(l i : ℝ)|) := by
    rw [← Real.exp_add, norm_ex, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
    (by ring)

private theorem thetaSeries_eq_phase_mul_tsum (z : Fin g → ℂ) (b : LayeredIndex (Fin g) M) : thetaSeries M Ω z b =
    thetaCharacteristicPhase b * ∑' l, ex (2 * (characteristicShift (point2 b) l ⬝ᵥ z)) * term Ω (point2 b) l := by
  rw [thetaSeries, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = characteristicShift (point2 b) l := by
    funext j; simp [characteristicShift, point2]
  have e' : 2 * (characteristicShift (point2 b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) = hcLe2 (point2 b).1 ⬝ᵥ hcLe2 (point2 b).2 +
      2 * (characteristicShift (point2 b) l ⬝ᵥ z) + (fun i => 2 * (l i : ℂ) + (point2 b).1 i) ⬝ᵥ hcLe2 (point2 b).2 := by
    simp only [dotProduct, characteristicShift, hcLe2, point2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [thetaCharacteristicPhase, term, ← ex_add2, ← ex_add2, ex]
  congr 1
  linear_combination Real.pi * I * e'

private theorem hasDerivAt_theta_series_along_line (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ)
    (b : LayeredIndex (Fin g) M) : HasDerivAt (fun s : ℂ => thetaSeries M (Ω + s • D) (z + s • w) b)
      (thetaCharacteristicPhase b * (Real.pi * I * ∑' l, (characteristicShift (point2 b) l ⬝ᵥ D *ᵥ characteristicShift (point2 b) l + 2 * (characteristicShift (point2 b) l ⬝ᵥ w)) *
        (ex (2 * (characteristicShift (point2 b) l ⬝ᵥ z)) * term Ω (point2 b) l))) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := uniform_exp_bound_weighted_theta_term h (point2 b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) : ex (2 * (characteristicShift (point2 b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D) (point2 b) l =
      ex (s * (characteristicShift (point2 b) l ⬝ᵥ D *ᵥ characteristicShift (point2 b) l + 2 * (characteristicShift (point2 b) l ⬝ᵥ w))) *
        (ex (2 * (characteristicShift (point2 b) l ⬝ᵥ z)) * term Ω (point2 b) l) := by
    simp only [term, ← ex_add2, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [thetaSeries_eq_phase_mul_tsum, e]
  refine (hasDerivAt_dominated_ex_tsum (lt_min one_pos (div_pos hε h0)) (summable_exp_neg_abs.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem normalized_period_deriv_eq_theta_sum (h : (Ω.map im).PosDef) (z : Fin g → ℂ) (b : LayeredIndex (Fin g) M) (e : Bool)
    (p : SymmetricIndex g) : deriv (fun s : ℂ => thetaSeries M (Ω + s • symmetricDirection p) z b) 0 / (2 * Real.pi * I) =
      thetaCharacteristicPhase b * weightedThetaSeries4 e Ω z (point2 b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ symmetricDirection p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [symmetricDirection, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (hasDerivAt_theta_series_along_line h (symmetricDirection p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, weightedThetaSeries4, thetaJetWeight]
  field_simp

theorem summable_norm_weighted_theta_terms (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (t : ThetaColumnIndex g) :
    Summable fun l => ‖thetaJetWeight e (characteristicShift b l) t * (ex (2 * (characteristicShift b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l => ‖(m.map (characteristicShift b l)).prod * (ex (2 * (characteristicShift b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := uniform_exp_bound_weighted_theta_term h b m ‖z‖
    exact (summable_exp_neg_abs.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [thetaJetWeight, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [thetaJetWeight, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [thetaJetWeight]
    · simpa [thetaJetWeight] using key [j]
  · simpa [thetaJetWeight] using key [p.1.1, p.1.2]

theorem weighted_theta_sum_add_lattice (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    weightedThetaSeries4 e Ω z (b + localShiftPoint l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (localShiftPoint l)) • weightedThetaSeries4 e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, weightedThetaSeries4, weightedThetaSeries4, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    thetaJetWeight e (characteristicShift b n) t * (ex (2 * (characteristicShift b n ⬝ᵥ z)) * term Ω b n)), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : characteristicShift (b + localShiftPoint l) n = characteristicShift b (n + l.1) := by
    funext i; simp [characteristicShift, localShiftPoint]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + localShiftPoint l).1 i) ⬝ᵥ hcLe2 (b + localShiftPoint l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (localShiftPoint l)) + (fun i => 2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ hcLe2 b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, hcLe2, localShiftPoint, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, ex_add2 _ (2 * _), ex_two_mul_int, mul_one,
    add_left_comm, ex_add2]
  ring

theorem left_jet_eq_weighted_theta_sum (h : CellAssignment P.1) (b : LayeredIndex (Fin g) M) :
    thetaJetEntry M P (.inl b) = thetaCharacteristicPhase b • weightedThetaSeries4 false P.1 0 (point2 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [thetaJetEntry, combinedThetaValue, weightedThetaSeries4, thetaJetWeight, thetaConstant, thetaSeries_eq_phase_mul_tsum]
  · simp [thetaJetEntry, combinedThetaValue, weightedThetaSeries4, thetaJetWeight]
  · exact normalized_period_deriv_eq_theta_sum h.2 0 b false p

theorem right_jet_eq_weighted_theta_sum (h : CellAssignment P.1) (b : LayeredIndex (Fin g) M) :
    thetaJetEntry M P (.inr b) = thetaCharacteristicPhase b • weightedThetaSeries4 true P.1 P.2 (point2 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [thetaJetEntry, combinedThetaValue, weightedThetaSeries4, thetaJetWeight, thetaSeries_eq_phase_mul_tsum]
  · have h1 := (hasDerivAt_theta_series_along_line h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single, mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [thetaJetEntry, combinedThetaValue, Sum.elim_inr, h1, weightedThetaSeries4, thetaJetWeight, ite_true]
    field_simp
  · exact normalized_period_deriv_eq_theta_sum h.2 P.2 b true p

theorem hasDerivAt_theta_series_point (h : CellAssignment P.1) (b : LayeredIndex (Fin g) M) (w : Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => thetaSeries M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, thetaJetEntry M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := hasDerivAt_theta_series_along_line h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (summable_norm_weighted_theta_terms h.2 true P.2 (point2 b) (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l, characteristicShift (point2 b) l ⬝ᵥ w * (ex (2 * (characteristicShift (point2 b) l ⬝ᵥ P.2)) * term P.1 (point2 b) l) =
      ∑ j, weightedThetaSeries4 true P.1 P.2 (point2 b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [thetaJetWeight, ite_true]; ring
  simp only [h3, right_jet_eq_weighted_theta_sum h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end PeriodLatticeRealization
