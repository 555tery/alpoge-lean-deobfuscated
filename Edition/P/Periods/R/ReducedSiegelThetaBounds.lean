/- Reading edition
Proves explicit norm bounds and exponential decay estimates for theta functions on reduced
period matrices. Every point of Siegel space is reduced by forward steps into a bounded
fundamental domain.
-/

import P.Periods.T.ThetaCorrespondencesAndReductionChains
import P.Periods.F.FourierExtractionAndThetaWronskianBounds

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem jet_norm_le_of_reduced : JetBound := by
  intro g R Ω hR h a j
  have hOneLeR : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR.bot_lt
  obtain ⟨s, b⟩ := summable_exp_neg_mul_l1_shift (t := 2 / R) (by positivity) a.1
  refine (tsum_of_norm_bounded (s.mul_left (R * Real.exp g)).hasSum fun l => ?_).trans ?_
  · change ‖j.elim 1 (shiftedIndex3 a l) * term Ω a l‖ ≤ _
    have q := h fun i => l i + a.1 i
    have e : ∀ i, shiftedIndex3 a l i = ((l i + a.1 i : ℝ) : ℂ) := fun i => by simp [shiftedIndex3]
    simp only [add_comm (a.1 _)]
    rw [norm_mul, norm_term]
    obtain ⟨x, hx⟩ : ∃ x : Fin g → ℝ, ∀ i, l i + a.1 i = x i := ⟨_, fun _ => rfl⟩
    simp only [hx] at q e ⊢
    have n : 0 ≤ 1 / R * ∑ i, |x i| := by positivity
    have w : ‖j.elim 1 (shiftedIndex3 a l)‖ ≤ R * Real.exp (1 / R * ∑ i, |x i|) := by
      cases j with
      | none => exact norm_one.trans_le (one_le_mul_of_one_le_of_one_le hOneLeR (Real.one_le_exp n))
      | some i =>
        rw [Option.elim_some, e, norm_real, Real.norm_eq_abs, ← inv_mul_le_iff₀ (by
          positivity), inv_eq_one_div]
        refine .trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        gcongr
        exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ i)
    have d : ∑ i, |x i| - g * (1 / 4) ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_le_sum (s := .univ) fun i _ =>
        show |x i| - 1 / 4 ≤ x i * x i by
        nlinarith [sq_nonneg (|x i| - 1 / 2), abs_mul_abs_self (x i)]
    have z : 0 ≤ 1 / R * (x ⬝ᵥ x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have u : 1 / R * (g : ℝ) ≤ g :=
      mul_le_of_le_one_left g.cast_nonneg (div_le_one_of_le₀ hOneLeR (by positivity))
    refine (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, div_eq_mul_one_div 2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) R.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left d (by
      positivity : (0 : ℝ) ≤ 1 / R), g.cast_nonneg (α := ℝ),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (z.trans q)]
  · rw [tsum_mul_left, pow_succ']
    rw [div_div_cancel₀ two_ne_zero, Fintype.card_fin] at b
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [← Real.exp_one_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]) g) (by positivity) (by positivity)

theorem IsSiegelReduced3.norm_theta_le_exp_decay (h : IsSiegelReduced3 Ω) {a : RealCoordinatePair (Fin g)}
    (ha : TorsionCongruent 2 a (scaledLatticePoint 4 (1, 0))) :
    ‖theta7 Ω a‖ ≤ 12 ^ (2 * (g + 1).factorial * g) *
      Real.exp (-(Real.pi / (32 * (g + 1).factorial) * imaginaryTrace2 Ω)) := by
  obtain ⟨k, hk⟩ := ha
  have := h.four_point_height_bound.norm_le_exp_bound2 (exp_bound_option_coord none) a fun l => h.trace_div_le_quadratic fun i => by
    have e := congrFun (congrArg Prod.fst hk) i
    simp only [scaledLatticePoint, integerToRealPair, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.one_apply,
      Int.cast_one, Nat.cast_ofNat] at e
    rcases le_or_gt 0 (k.1 i + 2 * l i) with c | c
    · have : (0 : ℝ) ≤ k.1 i + 2 * l i := by exact_mod_cast c
      exact le_abs.2 (.inl (by linarith))
    · have : (k.1 i + 2 * l i : ℝ) + 1 ≤ 0 := by exact_mod_cast c
      exact le_abs.2 (.inr (by linarith))
  rw [← first_jet_eq_weighted_theta, jets_none_eq_theta_char h.symm, Fintype.card_fin] at this
  convert this using 4
  ring

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem one_le_of_theta_norm_bound (h : IsPeriodMatrix Ω) {t : ℝ} (k : ∀ a,
    ‖theta7 Ω a‖ ≤ t) :
    1 ≤ t := by
  have e := theta_zero_fourier_coeff h 0
  have z : intVectorComplex (0 : Fin g → ℤ) = 0 := funext fun i => by simp [intVectorComplex]
  simp only [twistedFourierCoeff, real_vector_cast_zero, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, exp_pi_i_zero, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitBox 0) (f := fun x =>
    theta7 Ω (0, x))
    (by simp [volume_unit_box_zero]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, volume_unit_box_zero] using this

private theorem exists_theta_norm_bound (h : IsPeriodMatrix Ω) :
    ∃ t : ℝ, ∀ a, ‖theta7 Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := exists_rationalPairAbove_of_posDef h.2
  simp only [← jets_none_eq_theta_char h.1, first_jet_eq_weighted_theta]
  exact ⟨_, fun a => k.norm_le_exp_bound2 (exp_bound_option_coord none) a (m := 0) fun l => by
    simpa [imaginaryQuadForm] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem exists_reduced_equivalent (h : IsPeriodMatrix Ω) :
    ∃ W, ReflTransGen ForwardStep Ω W ∧ IsPeriodMatrix W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    IsHermiteReduced (W.map im) ∧ ∀ c, ∃ a, ‖theta7 W c‖ = ‖theta7 Ω a‖ := by
  obtain ⟨U, hU⟩ := exists_reduced_conjugate h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := ForwardStep.rotate Ω _ u
  have n₁ := exists_theta_norm_unimodular2 h _ u
  have e : unimodularConj U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [unimodularConj, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map
    (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.isPeriodMatrix h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := ForwardStep.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.isPeriodMatrix h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := exists_theta_norm_translate2 h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem exists_forwardStep_reduced (h : IsPeriodMatrix Ω) : ∃ W, IsSiegelReduced3 W ∧ ReflTransGen ForwardStep Ω W := by
  obtain ⟨t, ht⟩ := exists_theta_norm_bound h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖theta7 Ω a‖ ^ 4 ≤ 2 ^ k :=
    fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := one_le_of_theta_norm_bound h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, hWCondition, n⟩ := exists_reduced_equivalent h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, hWCondition⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((ForwardStep.invert W i).isPeriodMatrix hW) fun c => by
      obtain ⟨a, ha⟩ := exists_theta_norm_sq_partial_inv2 hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), diagonal_im_pos hW i]
      have := hk b
      rw [show ‖theta7 (partialInversion i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖theta7 Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (theta7 Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (ForwardStep.invert W i)).trans s'⟩

end Reduction24

end

namespace Reduction24

open Matrix Complex

theorem theta_level_error_lt_factorial_bound (g : ℕ) :
    4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (reductionConstant g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (reductionConstant g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [reductionConstant, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by
    positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have hgNonneg : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem theta_reduction_domain_explicit (g : ℕ) : IsFundamentalDomain2 (reductionConstant g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | IsSiegelReduced3 Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = imaginaryTrace2 Ω := by simp [trace, imaginaryTrace2]
  refine ⟨fun Ω h => h.isPeriodMatrix, fun Ω h => exists_forwardStep_reduced h, fun Ω h x => ?_, fun r =>
    ⟨_, isCompact_reduced_bounded_trace g r, fun Ω h => h.1.isPeriodMatrix, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.exists_theta_norm_ge_half le_rfl, ⟨1 / (2 * (reductionConstant g : ℝ) ^ g), _, _, _, ?_,
      theta_level_error_lt_factorial_bound g, fun Ω h => ⟨fun a => ?_, scaledLatticePoint 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.norm_theta_le_exp_decay ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z hZ k => h.eq_zero_of_hasDerivAt_eq_smul le_rfl hZ k⟩
  · have := h.four_point_height_bound x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [imaginaryQuadForm, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold reductionConstant
    positivity
  · refine (h.exists_shifted_wronskian_lower_bound le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold reductionConstant; positivity)]

theorem exists_computable_reduction_domain : ExistsComputableReductionDomain :=
  ⟨reductionConstant, fun g => 4 * (g + 1).factorial, by
    unfold reductionConstant; fun_prop, by fun_prop, fun g =>
    ⟨by unfold reductionConstant; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by
      omega)) _, by positivity,
      _, theta_reduction_domain_explicit g⟩⟩

end Reduction24
