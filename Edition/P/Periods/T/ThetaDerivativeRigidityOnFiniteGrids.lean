/- Reading edition
Uses exponential approximation estimates on sufficiently fine grids to find a large theta
value and show that proportional theta derivatives force the symmetric direction to
vanish.
-/

import P.Periods.F.FourierExtractionOfThetaSubseries
import P.Periods.W.WeightedThetaTailDecay

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {M : ℕ}

private theorem five_le_of_reductionConstant_le (hM : reductionConstant g ≤ M) : 5 ≤ M := by
  have h₁ : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
  have h₂ := Nat.factorial_pos (g + 2)
  unfold reductionConstant at hM
  nlinarith

private theorem exp_neg_mul_six_sq_lt_one (hM : reductionConstant g ≤ M) : Real.exp (-((g + 2) * M)) * (6 * M ^ 2) < 1 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast five_le_of_reductionConstant_le hM
  have h₁ := Real.pow_div_factorial_le_exp (2 * M : ℝ) (by positivity) 3
  have h₂ : Real.exp (2 * M) ≤ Real.exp ((g + 2) * M) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  norm_num [Nat.factorial] at h₁
  nlinarith [mul_pos (show (0 : ℝ) < M ^ 2 by positivity) (show (0 : ℝ) < 2 * M - 9 by linarith)]

private theorem exp_neg_lt_half (hM : reductionConstant g ≤ M) : Real.exp (-((g + 2) * M)) < 1 / 2 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast five_le_of_reductionConstant_le hM
  have := exp_neg_mul_six_sq_lt_one hM
  nlinarith [Real.exp_pos (-((g + 2 : ℝ) * M)), mul_self_nonneg (M - 5 : ℝ),
    mul_pos (Real.exp_pos (-((g + 2 : ℝ) * M))) (show (0 : ℝ) < 6 * M ^ 2 - 2 by nlinarith)]

private theorem weighted_theta_one_eq_theta_char (h : Ω.IsSymm) (a : V (Fin g)) : (weightedThetaConstant Ω a fun _ => 1) = thetaChar Ω a :=
  (jets_eq_weightedTheta a none).symm.trans (jets_none_eq_theta h a)

private theorem IsSiegelReduced3.weight_sub_const_norm_le_of_proportional (h : IsSiegelReduced3 Ω) (hM : reductionConstant g ≤ M) {p : (Fin g → ℝ) → ℂ} (hp : IsExpBounded2 p)
    {c : ℂ} (k : ∀ b : LayeredIndex (Fin g) M, weightedThetaConstant Ω (point2 b) p = c * weightedThetaConstant Ω (point2 b) fun _ => 1) {m : Fin g → ℤ}
    (hm : ∀ i, |m i| ≤ 2) : ‖p (fun i => m i / M) - c‖ ≤ Real.exp (-((g + 2) * M)) * (1 + ‖c‖) := by
  have hFiveLe := five_le_of_reductionConstant_le hM
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by omega]
  obtain ⟨u, -, hu⟩ := exists_coeffs_sum_weightedTheta_eq_latticeSum (N := M) (by omega) (0 : V (Fin g)) m
  have one : IsExpBounded2 fun _ : Fin g → ℝ => 1 := exp_bound_option_coord none
  have e₁ := hu Ω _ p h.four_point_height_bound hp
  have e₂ := hu Ω _ _ h.four_point_height_bound one
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at e₁ e₂
  have hAbsLe (i) : |(m i : ℝ) / M| ≤ 2 / M := by
    rw [abs_div, abs_of_pos m0]
    gcongr
    exact_mod_cast hm i
  have b₁ := h.norm_weighted_theta_tail_le hM hAbsLe hp 0
  have b₂ := h.norm_weighted_theta_tail_le hM hAbsLe one 0
  have e : latticeThetaSum M Ω 0 (fun i => m i / M) p = c * latticeThetaSum M Ω 0 (fun i => m i / M) fun _ => 1 := by
    rw [← e₁, ← e₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [k, mul_left_comm]
  have hNormPos : 0 < ‖gaussianPhase Ω 0 fun i => m i / M‖ := norm_pos_iff.2 (ex_ne_zero2 _)
  rw [e] at b₁
  generalize latticeThetaSum M Ω 0 (fun i => m i / M) (fun _ => 1) = S at b₁ b₂
  generalize (gaussianPhase Ω 0 fun i => m i / M) = G at b₁ b₂ hNormPos
  refine le_of_mul_le_mul_right ?_ hNormPos
  calc _ = ‖c * (S - 1 * G) - (c * S - p (fun i => m i / M) * G)‖ := by
        rw [← norm_mul]
        congr 1
        ring
    _ ≤ ‖c‖ * (Real.exp (-((g + 2) * M)) * ‖G‖) + Real.exp (-((g + 2) * M)) * ‖G‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ b₁)
        rw [norm_mul]
        gcongr
    _ = _ := by ring

private theorem IsSiegelReduced3.norm_entry_lt_one_of_eigen (h : IsSiegelReduced3 Ω) (hM : reductionConstant g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) (d : ∀ i j, ‖D i j‖ ≤ 1) {c : ℂ} (k : ∀ b : LayeredIndex (Fin g) M,
      weightedThetaConstant Ω (point2 b) (fun x => hcLe2 x ⬝ᵥ D *ᵥ hcLe2 x) = c * weightedThetaConstant Ω (point2 b) fun _ => 1) (i j : Fin g) : ‖D i j‖ < 1 := by
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by have := five_le_of_reductionConstant_le hM; omega]
  have hδ := exp_neg_lt_half hM
  have hAux := exp_neg_mul_six_sq_lt_one hM
  have δ0 := Real.exp_pos (-((g + 2 : ℝ) * M))
  have key := fun m => h.weight_sub_const_norm_le_of_proportional hM (exp_bound_quadratic_form d) k (m := m)
  generalize Real.exp (-((g + 2 : ℝ) * M)) = δ at hδ hAux δ0 key
  have c0 : ‖c‖ ≤ δ * (1 + ‖c‖) := by simpa [hcLe2, dotProduct] using key 0 (by simp)
  have c1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have bound (m : Fin g → ℤ) (hm : ∀ i, |m i| ≤ 2) :
      ‖(fun i => (m i : ℂ)) ⬝ᵥ D *ᵥ fun i => (m i : ℂ)‖ ≤ 4 * δ * M ^ 2 := by
    have e : hcLe2 (fun i => (m i : ℝ) / M) = (M : ℂ)⁻¹ • fun i => (m i : ℂ) := by
      funext i
      simp [hcLe2, div_eq_inv_mul]
    have := (norm_le_norm_sub_add _ c).trans (add_le_add (key m hm) c0)
    rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, norm_smul, norm_smul, norm_inv, norm_natCast,
      inv_mul_le_iff₀ m0, inv_mul_le_iff₀ m0] at this
    refine this.trans ?_
    nlinarith [mul_nonneg (mul_pos δ0 (pow_pos m0 2)).le (sub_nonneg.2 c1)]
  have cast (l : Fin g) : (fun i => ((Pi.single l 1 : Fin g → ℤ) i : ℂ)) = Pi.single l 1 := by
    funext i
    simp [Pi.single_apply]
  have small (l i : Fin g) : |(Pi.single l 1 : Fin g → ℤ) i| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have diag (l : Fin g) : ‖D l l‖ ≤ 4 * δ * M ^ 2 := by
    simpa [cast] using bound (Pi.single l 1) fun i => (small l i).trans one_le_two
  have off : ‖D i i + D j j + 2 * D i j‖ ≤ 4 * δ * M ^ 2 := by
    have := bound (Pi.single i 1 + Pi.single j 1) fun l =>
      (abs_add_le _ _).trans ((add_le_add (small i l) (small j l)).trans_eq one_add_one_eq_two)
    have e : (fun l => ((Pi.single i 1 + Pi.single j 1 : Fin g → ℤ) l : ℂ)) = Pi.single i 1 + Pi.single j 1 := by
      rw [← cast, ← cast]
      funext l
      simp
    rw [e] at this
    convert this using 2
    simp [mulVec_add, hD.apply i j]
    ring
  have two : ‖2 * D i j‖ ≤ ‖D i i + D j j + 2 * D i j‖ + ‖D i i‖ + ‖D j j‖ := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
    congr 1
    ring
  rw [norm_mul, Complex.norm_ofNat] at two
  linarith [diag i, diag j]

theorem IsSiegelReduced3.exists_char_theta_norm_ge_half (h : IsSiegelReduced3 Ω) (hM : reductionConstant g ≤ M) :
    ∃ b : LayeredIndex (Fin g) M, 1 / 2 ≤ ‖thetaChar Ω (point2 b)‖ := by
  by_contra! n
  have hFiveLe := five_le_of_reductionConstant_le hM
  obtain ⟨u, u1, hu⟩ := exists_coeffs_sum_weightedTheta_eq_latticeSum (N := M) (by omega) (0 : V (Fin g)) 0
  have one : IsExpBounded2 fun _ : Fin g → ℝ => 1 := exp_bound_option_coord none
  have e := hu Ω _ _ h.four_point_height_bound one
  have b := h.norm_weighted_theta_tail_le hM (v := fun _ => 0) (fun _ => by rw [abs_zero]; positivity) one 0
  have G : gaussianPhase Ω 0 (fun _ => 0) = 1 := by simp [gaussianPhase, hcLe2, dotProduct, ex_zero2]
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_div, weighted_theta_one_eq_theta_char h.symm] at e
  rw [← e, G, mul_one, norm_one, mul_one] at b
  have s : ‖∑ b, u b * thetaChar Ω (point2 b)‖ ≤ (∑ b, ‖u b‖) * (1 / 2) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul]
    gcongr
    exact (n b).le
  have t := norm_sub_norm_le 1 (∑ b, u b * thetaChar Ω (point2 b))
  rw [norm_one, norm_sub_rev] at t
  linarith [exp_neg_lt_half hM]

theorem IsSiegelReduced3.eq_zero_of_quadratic_theta_proportional (h : IsSiegelReduced3 Ω) (hM : reductionConstant g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ} (k : ∀ b : LayeredIndex (Fin g) M,
      weightedThetaConstant Ω (point2 b) (fun x => hcLe2 x ⬝ᵥ D *ᵥ hcLe2 x) = c * weightedThetaConstant Ω (point2 b) fun _ => 1) : D = 0 := by
  by_contra n
  obtain ⟨i₀, j₀, n⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! z
    exact n (Matrix.ext z)
  have : Nonempty (Fin g × Fin g) := ⟨(i₀, j₀)⟩
  obtain ⟨⟨i, j⟩, hMax⟩ := Finite.exists_max fun p : Fin g × Fin g => ‖D p.1 p.2‖
  have hNormPos2 : 0 < ‖D i j‖ := (norm_pos_iff.2 n).trans_le (hMax (i₀, j₀))
  have nm (s t) : ‖((D i j)⁻¹ • D) s t‖ = ‖D i j‖⁻¹ * ‖D s t‖ := by simp
  have := h.norm_entry_lt_one_of_eigen hM (hD.smul (D i j)⁻¹) (c := (D i j)⁻¹ * c)
    (fun s t => by rw [nm, inv_mul_le_one₀ hNormPos2]; exact hMax (s, t)) (fun b => by
      rw [mul_assoc, ← k]
      simp only [weightedThetaConstant_eq_tsum, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc, tsum_mul_left]) i j
  rw [nm, inv_mul_cancel₀ hNormPos2.ne'] at this
  exact this.false

theorem IsSiegelReduced3.eq_zero_of_product_deriv_proportional (h : IsSiegelReduced3 Ω) (hM : reductionConstant g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ}
    (k : ∀ b : LayeredIndex (Fin g) M, HasDerivAt (fun t : ℂ => thetaChar (Ω + t • D) (point2 b)) (c * thetaChar Ω (point2 b)) 0) : D = 0 := by
  have hPiINe : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  refine h.eq_zero_of_quadratic_theta_proportional hM hD (c := (Real.pi * I)⁻¹ * c) fun b => ?_
  have d := hasDerivAt_theta_period_direction h.siegelProof.2 D (point2 b)
  simp only [fun t : ℂ => jets_none_eq_theta (h.symm.add (hD.smul t)) (point2 b)] at d
  have e (l : Fin g → ℤ) : (hcLe2 fun i => (l i : ℝ) + (point2 b).1 i) = characteristicShift (point2 b) l := by
    funext i
    simp [hcLe2, characteristicShift]
  rw [weighted_theta_one_eq_theta_char h.symm, mul_assoc, ← d.unique (k b), inv_mul_cancel_left₀ hPiINe, weightedThetaConstant_eq_tsum]
  simp only [e]

end PeriodLatticeRealization
