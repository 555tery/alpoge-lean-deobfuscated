/- Reading edition
Bounds theta jet entries, finds a theta value of norm at least one half, and proves that
proportional directional derivatives force the direction to vanish.
-/

import P.Periods.T.TriangularThetaDerivativeTransforms
import P.Periods.S.ShiftedThetaWronskianLowerBound
import P.Periods.T.ThetaDerivativeRigidityOnFiniteGrids

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

private theorem norm_phase_eq_one4 (b : LayeredIndex (Fin g) M) : ‖thetaCharacteristicPhase b‖ = 1 := by
  rw [thetaCharacteristicPhase, complexify_dotProduct, norm_ex_real_eq_one]

private theorem norm_twisted_theta_term (b : V (Fin g)) (l : Fin g → ℤ) : ‖ex (2 * (characteristicShift b l ⬝ᵥ P.2)) * term P.1 b l‖ =
    Real.exp (-(Real.pi * shiftedImaginaryQuadraticForm P fun i => l i + b.1 i)) := by
  rw [norm_mul, norm_term_eq2, norm_ex, ← Real.exp_add, shiftedImaginaryQuadraticForm, imaginaryQuadForm]
  simp [characteristicShift, dotProduct, im_sum, mul_add, add_comm]

private theorem norm_weight_le_exp (e : Bool) (x : Fin g → ℝ) (t : ThetaColumnIndex g) :
    ‖thetaJetWeight e (hcLe2 x) t‖ ≤ Real.exp (2 * ∑ i, |x i|) := by
  have h0 : 0 ≤ ∑ i, |x i| := by positivity
  have h1 : 1 ≤ Real.exp (∑ i, |x i|) := Real.one_le_exp h0
  have h2 (j) : ‖hcLe2 x j‖ ≤ Real.exp (∑ i, |x i|) := exp_bound_option_coord (some j) x
  rw [two_mul, Real.exp_add]
  rcases t with (e' | j) | p
  · simp only [thetaJetWeight]
    split_ifs
    · simpa using one_le_mul_of_one_le_of_one_le h1 h1
    · rw [norm_zero]
      positivity
  · simp only [thetaJetWeight]
    split_ifs
    · exact (h2 j).trans (le_mul_of_one_le_right (by positivity) h1)
    · rw [norm_zero]
      positivity
  · exact (norm_mul_le _ _).trans (mul_le_mul (h2 _) (h2 _) (norm_nonneg _) (by positivity))

private theorem ThetaPointLowerBound.norm_jet_le {R : ℕ} (hM : M ≠ 0) (hR : R ≠ 0) (h : ThetaPointLowerBound M R P) (e : Bool)
    (b : LayeredIndex (Fin g) M) (t : ThetaColumnIndex g) :
    ‖weightedThetaSeries4 e P.1 P.2 (point2 b) t‖ ≤ Real.exp ((g + 4) * R) * 4 ^ g := by
  obtain ⟨h1, h2⟩ := summable_exp_neg_l1_shift (point2 b).1
  rw [Fintype.card_fin] at h2
  refine (tsum_of_norm_bounded (h1.hasSum.mul_left (Real.exp ((g + 4) * R))) fun l => ?_).trans (by gcongr)
  have hrZeroCond : (0 : ℝ) < R := by positivity
  have k := h.le fun i => M * l i + (b.1 i : ℕ)
  have e1 (i) : ((M * l i + (b.1 i : ℕ) : ℤ) : ℝ) / M = l i + (point2 b).1 i := by
    simp only [point2]
    push_cast
    field_simp
  have e2 : characteristicShift (point2 b) l = hcLe2 fun i => l i + (point2 b).1 i := by
    funext i
    simp [characteristicShift, hcLe2]
  rw [norm_mul, norm_twisted_theta_term, e2]
  refine (mul_le_mul_of_nonneg_right (norm_weight_le_exp e _ t) (by positivity)).trans ?_
  simp only [e1] at k
  simp only [add_comm ((point2 b).1 _)]
  have h3 : 3 * ∑ i, |l i + (point2 b).1 i| ≤ 3 * ((∑ i, (l i + (point2 b).1 i) ^ 2) / R) + g * R := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, show (g : ℝ) * R = ∑ _ : Fin g, (R : ℝ) by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hrZeroCond]
    nlinarith [sq_nonneg (2 * |l i + (point2 b).1 i| - R)]
  have h4 : 0 ≤ (∑ i, (l i + (point2 b).1 i) ^ 2) / R := by positivity
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left k Real.pi_pos.le, mul_le_mul_of_nonneg_right Real.pi_gt_three.le h4,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le hrZeroCond.le]

theorem norm_thetaJetEntry_le (g : ℕ) (hM : M ≠ 0) {R : ℕ} (hR : R ≠ 0) : ∀ P : ThetaEvaluationPoint g, CellAssignment P.1 →
    ThetaPointLowerBound M R P → ∀ r t, ‖thetaJetEntry M P r t‖ ≤ (3 ^ ((g + 4) * R) * 4 ^ g : ℕ) := by
  refine fun P hP h r t => le_trans (b := Real.exp ((g + 4) * R) * 4 ^ g) ?_ ?_
  swap
  · rw [show ((g + 4) * R : ℝ) = ((g + 4) * R : ℕ) by push_cast; ring, ← Real.exp_one_pow]
    push_cast
    gcongr
    exact Real.exp_one_lt_three.le
  cases r with
  | inl b =>
    rw [left_jet_eq_weighted_theta_sum hP, Pi.smul_apply, norm_smul, norm_phase_eq_one4, one_mul]
    refine ThetaPointLowerBound.norm_jet_le (P := (P.1, 0)) hM hR ⟨h.hReduced17, fun l => ?_⟩ _ _ _
    have := h.hReduced17 fun i => l i / M
    simp only [shiftedImaginaryQuadraticForm, imaginaryQuadForm, Pi.zero_apply, zero_im, mul_zero, Finset.sum_const_zero, add_zero, sq]
    rw [one_div_mul_eq_div] at this
    exact (sub_le_self _ R.cast_nonneg).trans this
  | inr b =>
    rw [right_jet_eq_weighted_theta_sum hP, Pi.smul_apply, norm_smul, norm_phase_eq_one4, one_mul]
    exact h.norm_jet_le hM hR _ _ _

private theorem theta_jet_translate (h : CellAssignment Ω) (a c : V (Fin g)) (j : Option (Fin g)) : ex (sym c a) * jets Ω (a + c) j =
    ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a) * (j.elim 0 (fun i => weightedThetaSeries4 true Ω (remaining_condition Ω a) c (.inl (.inr i))) +
      j.elim 1 (hcLe2 a.1) * weightedThetaSeries4 true Ω (remaining_condition Ω a) c (.inl (.inl true))) := by
  have hs t := (summable_norm_weighted_theta_terms h.2 true (remaining_condition Ω a) c t).of_norm
  rw [jet_eq_truncatedFamily_split, ← tsum_mul_left]
  simp only [mul_left_comm (ex (sym c a)), theta_term_translate h.1, mul_left_comm _ (ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)), tsum_mul_left]
  congr 1
  cases j with
  | none => simp [weightedThetaSeries4, thetaJetWeight]
  | some i =>
    simp only [Option.elim_some, weightedThetaSeries4]
    rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [thetaJetWeight, characteristicShift, hcLe2, Prod.fst_add, Pi.add_apply, ofReal_add, ite_true]
    ring

private theorem thetaSeries_eq_phase_mul_jet (h : CellAssignment P.1) (b : LayeredIndex (Fin g) M) :
    thetaSeries M P.1 P.2 b = thetaCharacteristicPhase b * weightedThetaSeries4 true P.1 P.2 (point2 b) (.inl (.inl true)) :=
  congrFun (right_jet_eq_weighted_theta_sum h b) (.inl (.inl true))

private theorem imaginaryQuadForm_add (h : Ω.IsSymm) (a : V (Fin g)) (x : Fin g → ℝ) :
    (imaginaryQuadForm Ω fun i => a.1 i + x i) = imaginaryQuadForm Ω a.1 + shiftedImaginaryQuadraticForm (Ω, remaining_condition Ω a) x := by
  have e (i) : (remaining_condition Ω a i).im = (Ω.map im *ᵥ a.1) i := by simp [remaining_condition, hcLe2, mulVec, dotProduct, im_sum]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  change imaginaryQuadForm Ω (a.1 + x) = _
  simp only [shiftedImaginaryQuadraticForm, imaginaryQuadForm, e, mulVec_add, add_dotProduct, dotProduct_add, s]
  rw [two_mul, ← dotProduct]
  ring

private theorem IsReducedThetaPoint.scaled_lattice_l1_le_quadratic (h : IsReducedThetaPoint M P) (hM : reductionConstant g ≤ M) (n : Fin g → ℤ) :
    (2 * g + 2) * ∑ i, |(n i : ℝ)| ≤ shiftedImaginaryQuadraticForm P fun i => M * n i := by
  have f1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have m : 16 * ((g + 2) * (g + 1).factorial : ℝ) ≤ M := by
    have : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
    exact_mod_cast (Nat.mul_le_mul_right _ this).trans hM
  have hStepAux5 : (0 : ℝ) ≤ g := g.cast_nonneg
  have rho_inv_mul_rho : (2 : ℝ) ≤ M := by nlinarith
  have k := h.nonneg n
  have e (c : ℝ) : (shiftedImaginaryQuadraticForm P fun i => c * n i) =
      c ^ 2 * imaginaryQuadForm P.1 (fun i => n i) + 2 * (c * ∑ i, n i * (P.2 i).im) := by
    change shiftedImaginaryQuadraticForm P (c • fun i => (n i : ℝ)) = _
    simp only [shiftedImaginaryQuadraticForm, imaginaryQuadForm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Pi.smul_apply, mul_assoc,
      ← Finset.mul_sum, sq]
  simp only [div_eq_inv_mul, e] at k ⊢
  have a := h.reduced.four_point_height_bound fun i => n i
  have b : ∑ i, |(n i : ℝ)| ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
    exact_mod_cast (Int.le_self_sq _).trans (sq_abs _).le
  have s : 0 ≤ ∑ i, |(n i : ℝ)| := by positivity
  push_cast at a
  generalize imaginaryQuadForm P.1 (fun i => n i) = y at k a ⊢
  have hyPos : 0 ≤ y := nonneg_of_mul_nonneg_right (s.trans (b.trans a)) (by positivity)
  have hProd15 := mul_nonneg (sq_nonneg (M : ℝ)) k
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul, mul_left_comm, sq,
    mul_assoc, mul_inv_cancel_left₀ (by positivity)] at hProd15
  have hMulLe68 := mul_le_mul_of_nonneg_left (b.trans a) (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
  have hFirstTerm : (2 * g + 2) * (2 * (g + 1).factorial) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hFirstTerm hyPos]

theorem IsReducedThetaPoint.exists_char_theta_norm_ge_half (h : IsReducedThetaPoint M P) (hM : reductionConstant g ≤ M) :
    ∃ b, 1 / 2 ≤ ‖thetaSeries M P.1 P.2 b‖ := by
  obtain ⟨Ω, z⟩ := P
  have hPos22 : CellAssignment Ω := h.reduced.siegelProof
  have hMBound : M ≠ 0 := ((show 0 < reductionConstant g by unfold reductionConstant; positivity).trans_le hM).ne'
  obtain ⟨E, hE⟩ := hPos22.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ : ∃ a, remaining_condition Ω a = z := hE ▸ E.surjective z
  have := NeZero.mk hMBound
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : LayeredIndex (Fin g) M => ‖thetaSeries M Ω (remaining_condition Ω a) b‖
  refine ⟨b, ?_⟩
  obtain ⟨u, u1, hu⟩ := exists_coeffs_sum_weightedTheta_eq_latticeSum hMBound a 0
  have one : IsExpBounded2 fun _ : Fin g → ℝ => 1 := exp_bound_option_coord none
  have e := hu Ω _ _ h.reduced.four_point_height_bound one
  have hs := h.reduced.four_point_height_bound.summable_weighted_gaussian2 one hMBound a.2 a.1
  simp only [latticeThetaSum, Pi.zero_apply, Int.cast_zero, zero_div, add_zero, one_mul] at e hs
  set G := Real.exp (-(Real.pi * imaginaryQuadForm Ω a.1)) with hG
  have hG7 : 0 < G := Real.exp_pos _
  have up (c : LayeredIndex (Fin g) M) : ‖weightedThetaConstant Ω (a + point2 c) fun _ => 1‖ = G * ‖thetaSeries M Ω (remaining_condition Ω a) c‖ := by
    have k := congrArg norm (theta_jet_translate hPos22 a (point2 c) none)
    rw [jets_eq_weightedTheta, norm_mul, norm_ex_real_eq_one, one_mul] at k
    rw [thetaSeries_eq_phase_mul_jet (P := (Ω, remaining_condition Ω a)) hPos22, norm_mul, norm_phase_eq_one4, one_mul]
    refine k.trans ?_
    simp [norm_ex, hG, remaining_condition, imaginaryQuadForm, hcLe2, dotProduct, mulVec, im_sum]
  have hLeMul3 : ‖∑' n : Fin g → ℤ, gaussianPhase Ω a.2 fun i => a.1 i + M * n i‖ ≤ G * ‖thetaSeries M Ω (remaining_condition Ω a) b‖ := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((up c).trans_le (mul_le_mul_of_nonneg_left (hb c) hG7.le)) (norm_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) u1
  obtain ⟨h1, h2⟩ := summable_exp_neg_l1_shift (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at h1 h2
  have hLeU := tsum_of_norm_bounded (h1.hasSum.mul_left (G * Real.exp (-(2 * g + 1))))
    (f := fun n => if n = 0 then 0 else gaussianPhase Ω a.2 fun i => a.1 i + M * n i) fun n => by
      split_ifs with hn
      · rw [norm_zero]
        positivity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have k1_2 : 1 ≤ ∑ i, |(n i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
        (Finset.single_le_sum (fun j _ => abs_nonneg (n j : ℝ)) (Finset.mem_univ i))
      have hProd15 := h.scaled_lattice_l1_le_quadratic hM n
      have hMulLe68 := mul_le_mul_of_nonneg_left k1_2 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
      rw [norm_theta_kernel, imaginaryQuadForm_add hPos22.1, hG, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
        (le_trans (by positivity) hProd15)]
  have u4 : Real.exp (-(2 * g + 1)) * 4 ^ g ≤ 1 / 2 := by
    have k : (2 : ℝ) ^ (2 * g + 1) ≤ Real.exp 1 ^ (2 * g + 1) :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    rw [Real.exp_one_pow, pow_succ, pow_mul] at k
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    norm_num at k ⊢
    linarith
  rw [hs.tsum_eq_add_tsum_ite 0] at hLeMul3
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at hLeMul3
  have hComparison := (norm_le_add_norm_add _ _).trans (add_le_add hLeMul3 (hLeU.trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))))
  rw [norm_theta_kernel, ← hG, mul_assoc] at hComparison
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left u4 hG7.le]) hG7

theorem IsSiegelReduced3.eq_zero_of_proportional_derivatives (h : IsSiegelReduced3 P.1) (hM : reductionConstant g ≤ M) (hQ : Q.1.IsSymm) {c d : ℂ}
    (hc : ∀ b, HasDerivAt (fun t : ℂ => combinedThetaValue M (P + t • Q) (.inl b)) (c * combinedThetaValue M P (.inl b)) 0)
    (hd : ∀ b, HasDerivAt (fun t : ℂ => combinedThetaValue M (P + t • Q) (.inr b)) (d * combinedThetaValue M P (.inr b)) 0) :
    Q = 0 := by
  obtain ⟨Ω, z⟩ := P
  obtain ⟨D, w⟩ := Q
  have hPos22 : CellAssignment Ω := h.siegelProof
  have phase (b : LayeredIndex (Fin g) M) : thetaCharacteristicPhase b ≠ 0 := ex_ne_zero2 _
  obtain rfl : D = 0 := h.eq_zero_of_product_deriv_proportional hM hQ (c := c) fun b => by
    have k : HasDerivAt (fun t : ℂ => thetaConstant M (Ω + t • D) b) (c * thetaConstant M Ω b) 0 := hc b
    simp only [fun t : ℂ => theta_constant_eq_phase_mul_char (hPos22.1.add (hQ.smul t)) b,
      theta_constant_eq_phase_mul_char hPos22.1] at k
    simpa only [mul_left_comm c, inv_mul_cancel_left₀ (phase b)] using k.const_mul (thetaCharacteristicPhase b)⁻¹
  obtain ⟨E, hE⟩ := hPos22.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ : ∃ a, remaining_condition Ω a = z := hE ▸ E.surjective z
  obtain ⟨J, hIndexJ⟩ := h.jetDeterminant_lower_bound hM a
  have hW : (jetDeterminant Ω fun i => a + point2 (J i)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at hIndexJ
    exact hIndexJ.not_gt (Real.exp_pos _)
  have zero := eq_zero_of_mulVec_eq_zero hW (v := fun j => j.elim (-(d / (2 * Real.pi * I) + hcLe2 a.1 ⬝ᵥ w)) w)
    (funext fun i => mul_left_cancel₀ (ex_ne_zero2 (sym (point2 (J i)) a)) <| by
      have k := hd (J i)
      simp only [combinedThetaValue, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero] at k
      have e := k.unique (hasDerivAt_theta_series_point (P := (Ω, remaining_condition Ω a)) hPos22 (J i) w)
      simp only [thetaSeries_eq_phase_mul_jet (P := (Ω, remaining_condition Ω a)) hPos22, right_jet_eq_weighted_theta_sum (P := (Ω, remaining_condition Ω a)) hPos22, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ (thetaCharacteristicPhase (J i)), mul_right_inj' (phase _)] at e
      rw [mulVec, dotProduct, Finset.mul_sum]
      simp only [of_apply, ← mul_assoc, theta_jet_translate hPos22]
      simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_option, Option.elim_none, Option.elim_some, add_mul,
        Finset.sum_add_distrib, mul_left_comm (hcLe2 a.1 _), Pi.zero_apply, mul_zero]
      refine mul_eq_zero_of_right _ ?_
      rw [dotProduct]
      field_simp
      linear_combination -e)
  exact Prod.ext rfl (funext fun j => congrFun zero (some j))

end PeriodLatticeRealization
