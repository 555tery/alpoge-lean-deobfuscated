/- Reading edition
Establishes explicit upper and lower bounds for theta coordinates, proves rigidity of
proportional directional derivatives, and derives triangular transformation laws for theta
jets.
-/

import P.Periods.T.ThetaJetTransformationAndComposition
import P.Periods.F.FourierBoundsForThetaJetDeterminants
import P.Periods.F.FourierExtractionAndThetaWronskianBounds

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

private theorem norm_theta_phase_eq_one (b : BoundedCoordinatePair (Fin g) M) : ‖characteristicPhase4 b‖ = 1 := by
  rw [characteristicPhase4, dot_product_complexify, norm_ex_ofReal]

private theorem norm_shifted_theta_term (b : RealCoordinatePair (Fin g)) (l : Fin g → ℤ) :
    ‖expPiI (2 * (shiftedIndex3 b l ⬝ᵥ P.2)) * term P.1 b l‖ =
    Real.exp (-(Real.pi * shiftedImaginaryQuadraticForm P fun i => l i + b.1 i)) := by
  rw [norm_mul, norm_term, norm_exp_pi_i, ← Real.exp_add, shiftedImaginaryQuadraticForm, imaginaryQuadForm]
  simp [shiftedIndex3, dotProduct, im_sum, mul_add, add_comm]

private theorem norm_jet_weight_le_exp (e : Bool) (x : Fin g → ℝ) (t : ThetaColumnIndex g) :
    ‖thetaJetWeight e (complexifyVector x) t‖ ≤ Real.exp (2 * ∑ i, |x i|) := by
  have h0 : 0 ≤ ∑ i, |x i| := by positivity
  have h1 : 1 ≤ Real.exp (∑ i, |x i|) := Real.one_le_exp h0
  have h2 (j) : ‖complexifyVector x j‖ ≤ Real.exp (∑ i, |x i|) := exp_bound_option_coord (some j) x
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

private theorem ThetaPointLowerBound.norm_theta_jet_le {R : ℕ} (hM : M ≠ 0) (hR : R ≠ 0) (h : ThetaPointLowerBound M R P)
    (e : Bool)
    (b : BoundedCoordinatePair (Fin g) M) (t : ThetaColumnIndex g) :
    ‖weightedThetaJetSeries e P.1 P.2 (boundedToRealPair b) t‖ ≤ Real.exp ((g + 4) * R) * 4 ^ g := by
  obtain ⟨h1, h2⟩ := summable_exp_neg_l1_shift (boundedToRealPair b).1
  rw [Fintype.card_fin] at h2
  refine (tsum_of_norm_bounded (h1.hasSum.mul_left (Real.exp ((g + 4) * R))) fun l => ?_).trans (by
    gcongr)
  have hrZeroCond : (0 : ℝ) < R := by positivity
  have k := h.le fun i => M * l i + (b.1 i : ℕ)
  have e1 (i) : ((M * l i + (b.1 i : ℕ) : ℤ) : ℝ) / M = l i + (boundedToRealPair b).1 i := by
    simp only [boundedToRealPair]
    push_cast
    field_simp
  have e2 : shiftedIndex3 (boundedToRealPair b) l = complexifyVector fun i =>
    l i + (boundedToRealPair b).1 i := by
    funext i
    simp [shiftedIndex3, complexifyVector]
  rw [norm_mul, norm_shifted_theta_term, e2]
  refine (mul_le_mul_of_nonneg_right (norm_jet_weight_le_exp e _ t) (by positivity)).trans ?_
  simp only [e1] at k
  simp only [add_comm ((boundedToRealPair b).1 _)]
  have h3 : 3 * ∑ i, |l i + (boundedToRealPair b).1 i| ≤ 3 * ((∑ i,
    (l i + (boundedToRealPair b).1 i) ^ 2) / R) + g * R := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, show (g : ℝ) * R = ∑ _ : Fin g, (R : ℝ) by
      simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hrZeroCond]
    nlinarith [sq_nonneg (2 * |l i + (boundedToRealPair b).1 i| - R)]
  have h4 : 0 ≤ (∑ i, (l i + (boundedToRealPair b).1 i) ^ 2) / R := by positivity
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left k Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le h4,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le hrZeroCond.le]

theorem norm_theta_jet_entry_le_nat (g : ℕ) (hM : M ≠ 0) {R : ℕ} (hR : R ≠ 0) :
    ∀ P : ThetaEvaluationPoint g, IsPeriodMatrix P.1 →
    ThetaPointLowerBound M R P → ∀ r t, ‖thetaJetEntry M P r t‖ ≤ (3 ^ ((g + 4) * R) * 4 ^ g : ℕ) := by
  refine fun P hP h r t => le_trans (b := Real.exp ((g + 4) * R) * 4 ^ g) ?_ ?_
  swap
  · rw [show ((g + 4) * R : ℝ) = ((g + 4) * R : ℕ) by push_cast; ring, ← Real.exp_one_pow]
    push_cast
    gcongr
    exact Real.exp_one_lt_three.le
  cases r with
  | inl b =>
    rw [thetaJetEntry_inl hP, Pi.smul_apply, norm_smul, norm_theta_phase_eq_one, one_mul]
    refine ThetaPointLowerBound.norm_theta_jet_le (P := (P.1, 0)) hM hR ⟨h.imLowerBound, fun l => ?_⟩ _ _ _
    have := h.imLowerBound fun i => l i / M
    simp only [shiftedImaginaryQuadraticForm, imaginaryQuadForm, Pi.zero_apply, zero_im, mul_zero, Finset.sum_const_zero,
      add_zero, sq]
    rw [one_div_mul_eq_div] at this
    exact (sub_le_self _ R.cast_nonneg).trans this
  | inr b =>
    rw [thetaJetEntry_inr hP, Pi.smul_apply, norm_smul, norm_theta_phase_eq_one, one_mul]
    exact h.norm_theta_jet_le hM hR _ _ _

private theorem theta_first_jet_add_eq (h : IsPeriodMatrix Ω) (a c : RealCoordinatePair (Fin g))
    (j : Option (Fin g)) : expPiI (symplecticPairing3 c a) * jets2 Ω (a + c) j =
    expPiI (complexifyVector a.1 ⬝ᵥ periodMap Ω a) * (j.elim 0 (fun i =>
      weightedThetaJetSeries true Ω (periodMap Ω a) c (.inl (.inr i))) +
      j.elim 1 (complexifyVector a.1) * weightedThetaJetSeries true Ω (periodMap Ω a) c (.inl (.inl true))) := by
  have hs t := (summable_weighted_theta_terms2 h.2 true (periodMap Ω a) c t).of_norm
  rw [jets_eq_tsum, ← tsum_mul_left]
  simp only [mul_left_comm (expPiI (symplecticPairing3 c a)), exp_pairing_mul_term_eq h.1,
    mul_left_comm _ (expPiI (complexifyVector a.1 ⬝ᵥ periodMap Ω a)), tsum_mul_left]
  congr 1
  cases j with
  | none => simp [weightedThetaJetSeries, thetaJetWeight]
  | some i =>
    simp only [Option.elim_some, weightedThetaJetSeries]
    rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [thetaJetWeight, shiftedIndex3, complexifyVector, Prod.fst_add, Pi.add_apply, ofReal_add,
      ite_true]
    ring

private theorem thetaSeries_eq_jetSeries (h : IsPeriodMatrix P.1) (b : BoundedCoordinatePair (Fin g) M) :
    thetaSeries M P.1 P.2 b = characteristicPhase4 b * weightedThetaJetSeries true P.1 P.2 (boundedToRealPair b)
      (.inl (.inl true)) :=
  congrFun (thetaJetEntry_inr h b) (.inl (.inl true))

private theorem imaginaryQuadForm_add2 (h : Ω.IsSymm) (a : RealCoordinatePair (Fin g)) (x : Fin g → ℝ) :
    (imaginaryQuadForm Ω fun i => a.1 i + x i) = imaginaryQuadForm Ω a.1 + shiftedImaginaryQuadraticForm (Ω, periodMap Ω a) x := by
  have e (i) : (periodMap Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    simp [periodMap, complexifyVector, mulVec, dotProduct, im_sum]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  change imaginaryQuadForm Ω (a.1 + x) = _
  simp only [shiftedImaginaryQuadraticForm, imaginaryQuadForm, e, mulVec_add, add_dotProduct, dotProduct_add, s]
  rw [two_mul, ← dotProduct]
  ring

private theorem IsReducedThetaPoint.scaled_lattice_l1_le_quadratic (h : IsReducedThetaPoint M P) (hM : reductionConstant g ≤ M)
    (n : Fin g → ℤ) :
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
    simp only [shiftedImaginaryQuadraticForm, imaginaryQuadForm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Pi.smul_apply, mul_assoc,
      ← Finset.mul_sum, sq]
  simp only [div_eq_inv_mul, e] at k ⊢
  have a := h.reduced.four_point_height_bound fun i => n i
  have b : ∑ i, |(n i : ℝ)| ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
    exact_mod_cast (Int.le_self_sq _).trans (sq_abs _).le
  have s : 0 ≤ ∑ i, |(n i : ℝ)| := by positivity
  push_cast at a
  generalize imaginaryQuadForm P.1 (fun i => n i) = y at k a ⊢
  have hyPos : 0 ≤ y := nonneg_of_mul_nonneg_right (s.trans (b.trans a)) (by positivity)
  have hBound105 := mul_nonneg (sq_nonneg (M : ℝ)) k
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by
    positivity), one_pow, one_mul, mul_left_comm, sq,
    mul_assoc, mul_inv_cancel_left₀ (by positivity)] at hBound105
  have hMulLe68 := mul_le_mul_of_nonneg_left (b.trans a) (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
  have hFirstTerm : (2 * g + 2) * (2 * (g + 1).factorial) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hFirstTerm hyPos]

theorem IsReducedThetaPoint.exists_theta_norm_ge_half (h : IsReducedThetaPoint M P) (hM : reductionConstant g ≤ M) :
    ∃ b, 1 / 2 ≤ ‖thetaSeries M P.1 P.2 b‖ := by
  obtain ⟨Ω, z⟩ := P
  have hPeriod12 : IsPeriodMatrix Ω := h.reduced.isPeriodMatrix
  have hMBound : M ≠ 0 := ((show 0 < reductionConstant g by unfold reductionConstant; positivity).trans_le hM).ne'
  obtain ⟨E, hE⟩ := hPeriod12.exists_period_map_equiv
  obtain ⟨a, rfl⟩ : ∃ a, periodMap Ω a = z := hE ▸ E.surjective z
  have := NeZero.mk hMBound
  obtain ⟨b, hb⟩ :=
    Finite.exists_max fun b : BoundedCoordinatePair (Fin g) M => ‖thetaSeries M Ω (periodMap Ω a) b‖
  refine ⟨b, ?_⟩
  obtain ⟨u, u1, hu⟩ := exists_coeffs_extract_theta_subseries hMBound a 0
  have one : IsExpBounded2 fun _ : Fin g → ℝ => 1 := exp_bound_option_coord none
  have e := hu Ω _ _ h.reduced.four_point_height_bound one
  have hs := h.reduced.four_point_height_bound.summable_weighted_gaussian2 one hMBound a.2 a.1
  simp only [latticeThetaSum, Pi.zero_apply, Int.cast_zero, zero_div, add_zero, one_mul] at e hs
  set G := Real.exp (-(Real.pi * imaginaryQuadForm Ω a.1)) with hG
  have hG7 : 0 < G := Real.exp_pos _
  have up (c : BoundedCoordinatePair (Fin g) M) :
    ‖twistedThetaValue Ω (a + boundedToRealPair c) fun _ =>
    1‖ = G * ‖thetaSeries M Ω (periodMap Ω a) c‖ := by
    have k := congrArg norm (theta_first_jet_add_eq hPeriod12 a (boundedToRealPair c) none)
    rw [first_jet_eq_weighted_theta, norm_mul, norm_ex_ofReal, one_mul] at k
    rw [thetaSeries_eq_jetSeries (P := (Ω, periodMap Ω a)) hPeriod12, norm_mul, norm_theta_phase_eq_one, one_mul]
    refine k.trans ?_
    simp [norm_exp_pi_i, hG, periodMap, imaginaryQuadForm, complexifyVector, dotProduct, mulVec, im_sum]
  have hLeMul3 : ‖∑' n :
    Fin g → ℤ, quadraticPhase Ω a.2 fun i =>
    a.1 i + M * n i‖ ≤ G * ‖thetaSeries M Ω (periodMap Ω a) b‖ := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((up c).trans_le (mul_le_mul_of_nonneg_left (hb c) hG7.le)) (norm_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) u1
  obtain ⟨h1, h2⟩ := summable_exp_neg_l1_shift (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at h1 h2
  have hLeU := tsum_of_norm_bounded (h1.hasSum.mul_left (G * Real.exp (-(2 * g + 1))))
    (f := fun n => if n = 0 then 0 else quadraticPhase Ω a.2 fun i => a.1 i + M * n i) fun n => by
      split_ifs with hn
      · rw [norm_zero]
        positivity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have k1_2 : 1 ≤ ∑ i, |(n i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
        (Finset.single_le_sum (fun j _ => abs_nonneg (n j : ℝ)) (Finset.mem_univ i))
      have hBound105 := h.scaled_lattice_l1_le_quadratic hM n
      have hMulLe68 := mul_le_mul_of_nonneg_left k1_2 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
      rw [norm_theta_kernel, imaginaryQuadForm_add2 hPeriod12.1, hG, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
        (le_trans (by positivity) hBound105)]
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

theorem IsSiegelReduced3.eq_zero_of_proportional_derivatives (h : IsSiegelReduced3 P.1) (hM : reductionConstant g ≤ M)
    (hQ : Q.1.IsSymm) {c d : ℂ}
    (hc : ∀ b, HasDerivAt (fun t : ℂ => combinedThetaValue M (P + t • Q) (.inl b))
      (c * combinedThetaValue M P (.inl b)) 0)
    (hd : ∀ b, HasDerivAt (fun t : ℂ => combinedThetaValue M (P + t • Q) (.inr b))
      (d * combinedThetaValue M P (.inr b)) 0) :
    Q = 0 := by
  obtain ⟨Ω, z⟩ := P
  obtain ⟨D, w⟩ := Q
  have hPeriod12 : IsPeriodMatrix Ω := h.isPeriodMatrix
  have phase (b : BoundedCoordinatePair (Fin g) M) : characteristicPhase4 b ≠ 0 := exp_pi_i_ne_zero _
  obtain rfl : D = 0 := h.eq_zero_of_hasDerivAt_eq_smul hM hQ (c := c) fun b => by
    have k : HasDerivAt (fun t : ℂ => thetaConstant M (Ω + t • D) b) (c * thetaConstant M Ω b) 0 :=
      hc b
    simp only [fun t : ℂ => thetaValue_eq_phase_mul_theta (hPeriod12.1.add (hQ.smul t)) b,
      thetaValue_eq_phase_mul_theta hPeriod12.1] at k
    simpa only [mul_left_comm c, inv_mul_cancel_left₀ (phase b)] using k.const_mul (characteristicPhase4 b)⁻¹
  obtain ⟨E, hE⟩ := hPeriod12.exists_period_map_equiv
  obtain ⟨a, rfl⟩ : ∃ a, periodMap Ω a = z := hE ▸ E.surjective z
  obtain ⟨J, hIndexJ⟩ := h.exists_shifted_wronskian_lower_bound hM a
  have hW : (jetDeterminant2 Ω fun i => a + boundedToRealPair (J i)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at hIndexJ
    exact hIndexJ.not_gt (Real.exp_pos _)
  have zero := eq_zero_of_mulVec_eq_zero hW (v := fun j =>
    j.elim (-(d / (2 * Real.pi * I) + complexifyVector a.1 ⬝ᵥ w)) w)
    (funext fun i => mul_left_cancel₀ (exp_pi_i_ne_zero (symplecticPairing3 (boundedToRealPair (J i)) a))
      <| by
      have k := hd (J i)
      simp only [combinedThetaValue, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero,
        add_zero] at k
      have e := k.unique (hasDerivAt_thetaSeries_translate (P := (Ω, periodMap Ω a)) hPeriod12 (J i) w)
      simp only [thetaSeries_eq_jetSeries (P := (Ω, periodMap Ω a)) hPeriod12,
        thetaJetEntry_inr (P := (Ω, periodMap Ω a)) hPeriod12, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ (characteristicPhase4 (J i)),
          mul_right_inj' (phase _)] at e
      rw [mulVec, dotProduct, Finset.mul_sum]
      simp only [of_apply, ← mul_assoc, theta_first_jet_add_eq hPeriod12]
      simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_option, Option.elim_none,
        Option.elim_some, add_mul,
        Finset.sum_add_distrib, mul_left_comm (complexifyVector a.1 _), Pi.zero_apply, mul_zero]
      refine mul_eq_zero_of_right _ ?_
      rw [dotProduct]
      field_simp
      linear_combination -e)
  exact Prod.ext rfl (funext fun j => congrFun zero (some j))

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

theorem HasBlockDeterminantShape.one2 : HasBlockDeterminantShape 1 (1 : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem HasBlockDeterminantShape.mul {c d : ℂ} {A B : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ}
    (hA : HasBlockDeterminantShape c A)
    (hB : HasBlockDeterminantShape d B) : HasBlockDeterminantShape (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, hDataZ⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, hDataZ, hZ']

private theorem weightedThetaJetSeries_vecMul_apply (h : IsPeriodMatrix Ω) (e : Bool) (z : Fin g →
    ℂ) (b : RealCoordinatePair (Fin g))
    (B : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ) (t : ThetaColumnIndex g) :
      (weightedThetaJetSeries e Ω z b ᵥ* B) t =
      ∑' l, (thetaJetWeight e (shiftedIndex3 b l) ᵥ* B) t *
        (expPiI (2 * (shiftedIndex3 b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [weightedThetaJetSeries, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ =>
    (summable_weighted_theta_terms2 h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, thetaJetWeight e (shiftedIndex3 b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem exists_thetaJetSeries_translate (h : IsPeriodMatrix Ω) (z : Fin g → ℂ) (a : RealCoordinatePair (Fin g)) :
    ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    HasBlockDeterminantShape 1 B ∧ ∀ b, weightedThetaJetSeries false Ω 0 b = weightedThetaJetSeries false Ω 0 b ᵥ* B ∧
      weightedThetaJetSeries true Ω (z + periodMap Ω a) b = (d * expPiI (symplecticPairing3 b a)) • weightedThetaJetSeries true
        Ω z (a + b) ᵥ* B := by
  let α := complexifyVector a.1
  let B : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, thetaJetWeight false x ᵥ* B = thetaJetWeight false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, thetaJetWeight, one_apply]
  have h₂ : ∀ x, thetaJetWeight true (α + x) ᵥ* B = thetaJetWeight true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, thetaJetWeight]
    · simp [B, vecMul, dotProduct, thetaJetWeight, one_apply]
    · simp [B, vecMul, dotProduct, thetaJetWeight, one_apply, mul_sub]
      ring
  refine ⟨expPiI (-(α ⬝ᵥ periodMap Ω a) - 2 * (α ⬝ᵥ z)), B, exp_pi_i_ne_zero _, ⟨_, _, _, _, rfl, by
    simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [weightedThetaJetSeries_vecMul_apply h, h₁, weightedThetaJetSeries]
  · rw [Pi.smul_apply, weightedThetaJetSeries_vecMul_apply h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : shiftedIndex3 (a + b) l = α + shiftedIndex3 b l :=
      funext fun i => by simp [shiftedIndex3, complexifyVector, α]; ring
    have e₂ : expPiI (2 * (shiftedIndex3 b l ⬝ᵥ (z + periodMap Ω a))) = expPiI
      (-(α ⬝ᵥ periodMap Ω a) - 2 * (α ⬝ᵥ z)) *
        expPiI (2 * ((α + shiftedIndex3 b l) ⬝ᵥ z)) * (expPiI (α ⬝ᵥ periodMap Ω a) * expPiI
          (2 * (shiftedIndex3 b l ⬝ᵥ periodMap Ω a))) := by
      simp only [← exp_pi_i_add, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(thetaJetWeight true (shiftedIndex3 b l) t * expPiI (-(α ⬝ᵥ periodMap Ω a) - 2 *
      (α ⬝ᵥ z)) *
      expPiI (2 * ((α + shiftedIndex3 b l) ⬝ᵥ z)))) * exp_pairing_mul_term_eq h.1 b a l

theorem SymplecticAutomorphism.ThetaTransforms.exists_thetaJetSeries_transform {W : Matrix (Fin g) (Fin g) ℂ} {T : SymplecticAutomorphism (Fin g)} {κ : ℂ}
    (h : T.ThetaTransforms Ω W κ) (hPeriod12 : IsPeriodMatrix Ω) (hW : IsPeriodMatrix W) :
      ∃ B, HasBlockDeterminantShape κ B ∧ ∀ e c, weightedThetaJetSeries e Ω 0 c =
      (κ * expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map c))) • weightedThetaJetSeries e W 0
        (T.map c + scaledLatticePoint 2 T.unitCharacteristic) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, hDataZ, hq⟩ := exists_quadratic_monomial_transform A
  choose δ hδ using h.exists_second_moment_correction hPeriod12 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [hDataZ, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, IsPeriodMatrix U → ∀ b, ∑' l,
    term U b l = theta7 U b := fun hU b => by
    simp [← jets_none_eq_theta_char hU.1, jets_eq_tsum]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, weightedThetaJetSeries, thetaJetWeight, exp_pi_i_zero, null hPeriod12, null hW, h.2.2 c,
        twisted_translate, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, weightedThetaJetSeries, thetaJetWeight]
    · simpa [vecMul, dotProduct, weightedThetaJetSeries, thetaJetWeight, exp_pi_i_zero,
        jets_eq_tsum] using h.first_jet_transform hPeriod12 hW hper c j
  · have s₁ := (summable_norm_prod_mul_term hW.2 (T.map c + scaledLatticePoint 2 T.unitCharacteristic) []).of_norm.mul_left
      (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : SymmetricIndex g) _ =>
      (summable_norm_prod_mul_term hW.2 (T.map c + scaledLatticePoint 2 T.unitCharacteristic) [q.1.1, q.1.2]).of_norm.mul_left
        (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by
          simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [weightedThetaJetSeries_vecMul_apply hW]
    simp only [weightedThetaJetSeries, thetaJetWeight, dotProduct_zero, mul_zero, exp_pi_i_zero, one_mul, e₁,
      ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, thetaJetWeight]

end Reduction24

end
