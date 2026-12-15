/- Reading edition
Proves analytic dependence of theta jets on period matrices and computes directional
derivatives of theta series and translated theta characteristics by differentiating
convergent sums.
-/

import P.Periods.T.ThetaJetSeriesConvergence

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem analyticOnNhd_theta_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E}
    (hU : IsOpen U) {W : E → Matrix ν ν ℂ} (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U)
    (h : ∀ u ∈ U, ((W u).map im).PosDef) (a : V ν) (j : Option ν) : AnalyticOnNhd ℂ (fun u => jets (W u) a j) U := by
  simp only [jet_eq_truncatedFamily_split]
  refine analyticOnNhd_tsum_of_local_bound hU (fun l => DifferentiableOn.const_mul (differentiable_ex.comp_differentiableOn ?_) _) fun u hu => ?_
  · simp only [dotProduct, mulVec]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun j _ => (hW i j).mul_const _) _).add_const _
  · obtain ⟨ε, hε, K, hK⟩ := term_bound_near_period (h u hu) a j.toList.length
    obtain ⟨K', hK'⟩ := monomial_growth_bound a j.toList
    have h1 : ∀ᶠ x in 𝓝 u, ∀ i j, ‖W x i j - W u i j‖ ≤ ε := by
      simp only [Filter.eventually_all]
      intro i j
      filter_upwards [Metric.tendsto_nhds.1 ((hW i j).continuousOn.continuousAt (hU.mem_nhds hu)).tendsto ε hε]
        with x hx using ((dist_eq_norm _ _).symm.trans_lt hx).le
    refine ⟨fun l => |K'| * (K * Real.exp (-∑ i, |(l i : ℝ)|)), (summable_exp_neg_abs.mul_left _).mul_left _, ?_⟩
    filter_upwards [h1] with x hx l
    have h2 : ‖j.elim 1 (characteristicShift a l)‖ ≤ |K'| * Real.exp (j.toList.length * ∑ i, |(l i : ℝ)|) :=
      (le_of_eq (by cases j <;> simp)).trans ((hK' l).trans (by gcongr; exact le_abs_self _))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hK _ hx l) (abs_nonneg _)))

theorem hasDerivAt_dominated_ex_tsum {ι : Type} {c t : ι → ℂ} {u : ι → ℝ} {r : ℝ} (hr : 0 < r) (hu : Summable u)
    (hb : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) r, ‖ex (s * c l) * t l‖ ≤ u l) :
    HasDerivAt (fun s => ∑' l, ex (s * c l) * t l) (Real.pi * I * ∑' l, c l * t l) 0 := by
  have hd : ∀ l, DifferentiableOn ℂ (fun s => ex (s * c l) * t l) (Metric.ball 0 r) := fun l =>
    ((differentiable_ex.comp (by fun_prop)).mul_const _).differentiableOn
  have h1 := (differentiableOn_tsum_of_summable_norm hu hd Metric.isOpen_ball hb).differentiableAt
    (Metric.ball_mem_nhds 0 hr)
  have h2 := hasSum_deriv_of_summable_norm hu hd Metric.isOpen_ball hb (Metric.mem_ball_self hr)
  have h3 : ∀ l, deriv (fun s => ex (s * c l) * t l) 0 = Real.pi * I * (c l * t l) := fun l => by
    have := ((((hasDerivAt_id (0 : ℂ)).mul_const (c l)).const_mul (Real.pi * I)).cexp.mul_const (t l)).deriv
    simpa [ex, mul_assoc] using this
  simp only [h3] at h2
  rw [← tsum_mul_left, h2.tsum_eq]
  exact h1.hasDerivAt

theorem hasDerivAt_theta_period_direction (h : (Ω.map im).PosDef) (D : Matrix ν ν ℂ) (a : V ν) :
    HasDerivAt (fun s : ℂ => jets (Ω + s • D) a none)
      (Real.pi * I * ∑' l, (characteristicShift a l ⬝ᵥ D *ᵥ characteristicShift a l) * term Ω a l) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := term_bound_near_period h a 0
  have e : ∀ (s : ℂ) l, term (Ω + s • D) a l = ex (s * (characteristicShift a l ⬝ᵥ D *ᵥ characteristicShift a l)) * term Ω a l := fun s l => by
    rw [term, term, ← ex_add2, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : ν × ν, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [jet_eq_truncatedFamily_split, Option.elim, one_mul, e]
  refine hasDerivAt_dominated_ex_tsum (div_pos hε h0) (summable_exp_neg_abs.mul_left K) fun l s hs => ?_
  rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hs
  simpa [e] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : ν × ν => ‖D p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.le) l

theorem translate_theta_char_eq_tsum (h : Ω.IsSymm) (c a : V ν) : translateWitt 1 c (thetaChar Ω) a =
    ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a) * ∑' l, ex (2 * (characteristicShift c l ⬝ᵥ remaining_condition Ω a)) * term Ω c l := by
  rw [translateWitt, ← jets_none_eq_theta h, jet_eq_truncatedFamily_split, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e₁ : characteristicShift (a + c) l = hcLe2 a.1 + characteristicShift c l := funext fun i => by simp [characteristicShift, hcLe2]; ring
  have e₂ : ∀ b : V ν, (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • characteristicShift b l - hcLe2 b.1 := fun b =>
    funext fun i => by simp [characteristicShift, hcLe2]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [Option.elim, one_mul, ← ex_add2, sym, remaining_condition, ofReal_sub, ← complexify_dotProduct, ofReal_one,
    Prod.fst_add, Prod.snd_add, complexify_add, mulVec_add, add_dotProduct, dotProduct_add, two_smul, sub_dotProduct,
    dotProduct_mulVec_symm h (hcLe2 a.1) (characteristicShift c l), dotProduct_comm (hcLe2 c.2)]
  congr 1
  ring

theorem hasDerivAt_theta_linear_twist (h : (Ω.map im).PosDef) (c : V ν) (z : ν → ℂ) :
    HasDerivAt (fun s : ℂ => ∑' l, ex (s * (2 * (characteristicShift c l ⬝ᵥ z))) * term Ω c l)
      (2 * Real.pi * I * ((fun i => jets Ω c (some i)) ⬝ᵥ z)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := term_bound_near_period h c (Real.pi * (2 * ‖z‖))
  have h1 := hasDerivAt_dominated_ex_tsum (c := fun l => 2 * (characteristicShift c l ⬝ᵥ z)) (t := term Ω c) one_pos
    ((summable_exp_neg_abs.mul_left K).mul_left (Real.exp (Real.pi * (2 * ‖z‖) * ∑ i, |c.1 i|))) fun l s hs => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by simpa using hε.le) l) (Real.exp_pos _).le)
      rw [norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_ex, ← mul_add, ← Finset.sum_add_distrib,
        mul_assoc, ← mul_neg]
      gcongr
      have h2 : ‖characteristicShift c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, mul_comm, add_comm]
        exact mul_le_mul (norm_le_pi_norm z i) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _) (norm_nonneg _)
      refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
      exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  convert h1 using 1
  have h3 : HasSum (fun l => ∑ i, characteristicShift c l i * term Ω c l * z i) ((fun i => jets Ω c (some i)) ⬝ᵥ z) :=
    hasSum_sum fun i _ => (summable_jet_term h c (some i)).of_norm.hasSum.mul_right _
  rw [← h3.tsum_eq, mul_comm 2, mul_right_comm _ 2, mul_assoc _ 2, ← tsum_mul_left (a := 2)]
  congr 2
  funext l
  rw [dotProduct, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem hasDerivAt_translate_theta_char (h : CellAssignment Ω) (c a : V ν) : HasDerivAt (fun t : ℝ => translateWitt 1 c (thetaChar Ω) (t • a))
    (2 * Real.pi * I * ((fun i => jets Ω c (some i)) ⬝ᵥ remaining_condition Ω a)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => ex (s * s * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a))) 0 0 := by
    simpa [ex] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := HasDerivAt.comp_ofReal (z := 0) (h1.mul (hasDerivAt_theta_linear_twist h.2 c (remaining_condition Ω a)))
  convert h2 using 1
  · funext t
    simp only [translate_theta_char_eq_tsum h.1, periodMap_smul, Prod.smul_fst, complexify_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Pi.mul_apply, mul_assoc, mul_left_comm (t : ℂ) 2]
  · simp [ex]

end PeriodLatticeRealization
