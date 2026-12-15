/- Reading edition
Develops quadratic-curvature lower bounds for log-type functions on ℂ, with closure under
products, constants, Gaussians and analytic powers, and combines them with circle averages
to bound a value by a ball integral.
-/

import P.Hypersurfaces.S.SmoothFormMetricStructures
set_option autoImplicit false

open MeasureTheory Metric Set Filter Topology Real MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.SubmeanVolumeBound
variable {p : ℕ}

theorem measurePreserving_affine_rotation (w₀ : Fin p → ℂ) {c : ℂ} (hc : ‖c‖ = 1) : MeasurePreserving (fun z : Fin p → ℂ => w₀ + c • z) volume volume :=
  volume_preserving_pi (f := fun i (x : ℂ) => w₀ i + c * x) fun i => (measurePreserving_add_left volume (w₀ i)).comp
    (rotation ⟨c, mem_sphere_zero_iff_norm.2 hc⟩).measurePreserving

theorem add_smul_mem_ball2 (w₀ : Fin p → ℂ) {r : ℝ} {c : ℂ} (hc : ‖c‖ ≤ 1) {z : Fin p → ℂ} (hz : z ∈ ball (0 : Fin p → ℂ) r) :
    w₀ + c • z ∈ ball w₀ r := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt (mem_ball_zero_iff.1 hz)

theorem mean2 {G : (Fin p → ℂ) → ℝ} {w₀ : Fin p → ℂ} {r a : ℝ} (hG : ContinuousOn G (ball w₀ r))
    (h : ∀ z ∈ ball (0 : Fin p → ℂ) r, a ≤ circleAverage (fun ζ => G (w₀ + ζ • z)) 0 1) :
    ENNReal.ofReal a * volume (ball w₀ r) ≤ ∫⁻ w in ball w₀ r, ‖G w‖ₑ := by
  have n1 : ∀ θ, ‖circleMap 0 1 θ‖ = 1 := fun θ => by simp
  have e : ∀ θ, ∫⁻ z in ball (0 : Fin p → ℂ) r, ‖G (w₀ + circleMap 0 1 θ • z)‖ₑ = ∫⁻ w in ball w₀ r, ‖G w‖ₑ := fun θ => by
    have m := (measurePreserving_affine_rotation w₀ (n1 θ)).restrict_preimage (s := ball w₀ r) measurableSet_ball
    have q : (fun z : Fin p → ℂ => w₀ + circleMap 0 1 θ • z) ⁻¹' ball w₀ r = ball 0 r := by
      ext z
      rw [mem_preimage, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, n1, one_mul, mem_ball_zero_iff]
    rw [q] at m
    have a : AEMeasurable (fun w => ‖G w‖ₑ) (volume.restrict (ball w₀ r)) := (hG.aemeasurable measurableSet_ball).enorm
    rw [← m.map_eq] at a ⊢
    exact (lintegral_map' a m.measurable.aemeasurable).symm
  have hMeetEq : AEMeasurable (Function.uncurry fun (z : Fin p → ℂ) (θ : ℝ) => ‖G (w₀ + circleMap 0 1 θ • z)‖ₑ)
      ((volume.restrict (ball (0 : Fin p → ℂ) r)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    have c : Continuous fun q : (Fin p → ℂ) × ℝ => w₀ + circleMap 0 1 q.2 • q.1 :=
      continuous_const.add (((continuous_circleMap 0 1).comp continuous_snd).smul continuous_fst)
    exact ((hG.comp c.continuousOn fun q hq => add_smul_mem_ball2 w₀ (n1 _).le hq.1).aemeasurable
      (measurableSet_ball.prod measurableSet_Ioc)).enorm
  have pos : 0 < 2 * π := two_pi_pos
  have k : ∫⁻ _z in ball (0 : Fin p → ℂ) r, ENNReal.ofReal (2 * π * a) ≤
      ∫⁻ z in ball (0 : Fin p → ℂ) r, ∫⁻ θ in Ioc 0 (2 * π), ‖G (w₀ + circleMap 0 1 θ • z)‖ₑ := by
    refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
    refine le_trans ?_ (enorm_integral_le_lintegral_enorm _)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (Real.ofReal_le_enorm _)
    have := h z hz
    rw [circleAverage_def, smul_eq_mul, le_inv_mul_iff₀ pos, intervalIntegral.integral_of_le pos.le] at this
    exact this
  rw [lintegral_lintegral_swap hMeetEq] at k
  simp only [e] at k
  rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul pos.le, mul_assoc,
    mul_comm (∫⁻ w in ball w₀ r, ‖G w‖ₑ), ← Measure.addHaar_ball_center volume w₀] at k
  exact (ENNReal.mul_le_mul_iff_right (by simpa using pi_pos) ENNReal.ofReal_ne_top).1 k

theorem hEvenMomentLe {g : ℂ → ℝ} {a : ℝ} (a0 : 0 < a) (hgPos2 : ∀ z, 0 < g z) (hg : ContinuousOn g (sphere 0 |1|))
    (h : log a ≤ circleAverage (fun z => log (g z)) 0 1) : a ≤ circleAverage g 0 1 := by
  have i : CircleIntegrable (fun z => a⁻¹ • g z) 0 1 := (hg.const_smul a⁻¹).circleIntegrable'
  have := circleAverage_mono (f₂ := fun z => (log a - 1) + a⁻¹ • g z) (hg.log fun z _ => (hgPos2 z).ne').circleIntegrable'
    ((circleIntegrable_const _ _ _).add i) fun z _ => by
      have := log_le_sub_one_of_pos (div_pos (hgPos2 z) a0)
      rw [log_div (hgPos2 z).ne' a0.ne', div_eq_inv_mul] at this
      rw [smul_eq_mul]
      linarith
  rw [circleAverage_fun_add (circleIntegrable_const _ _ _) i, circleAverage_const, circleAverage_fun_smul, smul_eq_mul] at this
  have k : 1 ≤ a⁻¹ * circleAverage g 0 1 := by linarith
  rwa [le_inv_mul_iff₀ a0, mul_one] at k

theorem smul {Ψ psiPrime3 : ℂ → ℝ} {κ κ' : ℝ} (h : HasLogSupport Ψ 0 κ) (h' : HasLogSupport psiPrime3 0 κ') :
    HasLogSupport (fun t => Ψ t * psiPrime3 t) 0 (κ + κ') := by
  obtain ⟨g, C, a, b, c⟩ := h
  obtain ⟨g', C', a', b', c'⟩ := h'
  refine ⟨fun t => g t + g' t, C + C', a.add a', by rw [Complex.add_re, exp_add, b, b'], ?_⟩
  filter_upwards [c, c'] with t u u'
  refine le_trans (le_of_eq ?_) (mul_le_mul u u' (exp_pos _).le ((exp_pos _).le.trans u))
  rw [← exp_add, Complex.add_re]
  congr 1
  ring

theorem logSupport_of_le {Ψ psiPrime3 : ℂ → ℝ} {κ κ' : ℝ} (h : HasLogSupport Ψ 0 κ) (k : κ' ≤ κ) (e : Ψ 0 = psiPrime3 0) (l : ∀ t, Ψ t ≤ psiPrime3 t) :
    HasLogSupport psiPrime3 0 κ' := by
  obtain ⟨g, C, a, b, c⟩ := h
  refine ⟨g, C, a, b.trans e, c.mono fun t u => le_trans (exp_le_exp.2 ?_) (u.trans (l t))⟩
  nlinarith [sq_nonneg ‖t - 0‖]

theorem curvatureBound_const {η : ℝ} (h : 0 < η) : HasLogSupport (fun _ => η) 0 0 :=
  ⟨fun _ => (log η : ℝ), 0, analyticAt_const, by rw [Complex.ofReal_re, exp_log h],
    Eventually.of_forall fun t => by simp only [Complex.ofReal_re, zero_mul, add_zero, sub_zero, exp_log h, le_refl]⟩

theorem curvatureBound_gaussian (c : ℝ) (a z : Fin p → ℂ) :
    HasLogSupport (fun t => exp (c * ∑ i, ‖a i + t * z i‖ ^ 2)) 0 (c * ∑ i, ‖z i‖ ^ 2) := by
  have e : ∀ t : ℂ, ((c : ℂ) * ∑ i, (((‖a i‖ ^ 2 : ℝ) : ℂ) + 2 * starRingEnd ℂ (a i) * z i * t)).re +
      (c * ∑ i, ‖z i‖ ^ 2) * ‖t‖ ^ 2 = c * ∑ i, ‖a i + t * z i‖ ^ 2 := fun t => by
    rw [Complex.re_ofReal_mul, Complex.re_sum, mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Complex.add_re, Complex.ofReal_re]
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  refine ⟨fun t => (c : ℂ) * ∑ i, (((‖a i‖ ^ 2 : ℝ) : ℂ) + 2 * starRingEnd ℂ (a i) * z i * t), 0,
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)),
    congrArg exp ?_, Eventually.of_forall fun t => le_of_eq (congrArg exp ?_)⟩
  · rw [← e, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  · rw [← e, sub_zero, zero_mul, sub_zero]

theorem curvatureBound_norm_pow {φ : ℂ → ℂ} (h : AnalyticAt ℂ φ 0) (h0 : φ 0 ≠ 0) (ε : ℝ) : HasLogSupport (fun t => ‖φ t‖ ^ ε) 0 0 := by
  have e : ∀ t, φ t ≠ 0 → exp ((ε : ℂ) * (Complex.log (φ t / φ 0) + (log ‖φ 0‖ : ℝ))).re = ‖φ t‖ ^ ε := fun t ht => by
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
      log_div (norm_ne_zero_iff.2 ht) (norm_ne_zero_iff.2 h0), sub_add_cancel, rpow_def_of_pos (norm_pos_iff.2 ht), mul_comm]
  refine ⟨fun t => (ε : ℂ) * (Complex.log (φ t / φ 0) + (log ‖φ 0‖ : ℝ)), 0, analyticAt_const.mul
    (((h.div_const (c := φ 0)).clog (by rw [div_self h0]; exact Complex.one_mem_slitPlane)).add analyticAt_const), e 0 h0, ?_⟩
  filter_upwards [h.continuousAt.eventually_ne h0] with t ht
  rw [zero_mul, zero_mul, add_zero, sub_zero, e t ht]

theorem norm_sq_le_sum_norm_sq10 (z : Fin p → ℂ) : ‖z‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
  rw [← le_sqrt (norm_nonneg _) (by positivity), pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  exact fun i => le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem volume_lower_bound_of_logSupport {v : (Fin p → ℂ) → ℝ} {w₀ : Fin p → ℂ} {r K B : ℝ} {Δ : MvPolynomial (Fin p) ℂ} (hrPos13 : 0 < r)
    (hK : K * r ^ 2 ≤ 1) (hDeltaNe17 : eval w₀ Δ ≠ 0) (hWitness : ∀ w ∈ ball w₀ r, eval w Δ ≠ 0 → ContinuousAt v w ∧ 0 < v w ∧ v w ≤ B ∧
      ∀ z, HasLogSupport (fun t => v (w + t • z)) 0 (-(K * ‖z‖ ^ 2)))
    (H : ∀ G : (Fin p → ℂ) → ℝ, (∀ y, 0 < G y) → (∀ y ∈ ball w₀ r, ContinuousAt G y ∧
      ∀ z, HasLogSupport (fun t => G (y + t • z)) 0 0) → ∀ z ∈ ball (0 : Fin p → ℂ) r,
        log (G w₀) ≤ circleAverage (fun ζ => log (G (w₀ + ζ • z))) 0 1) :
    ENNReal.ofReal (v w₀ * r ^ (2 * p)) ≤
      ENNReal.ofReal (2 * (exp p * exp 1)) * ∫⁻ w in {w ∈ ball w₀ r | eval w Δ ≠ 0}, ENNReal.ofReal (v w) := by
  have hDelta7 : Continuous fun w : Fin p → ℂ => eval w Δ := MvPolynomial.continuous_eval Δ
  obtain ⟨D, hD⟩ := (isCompact_closedBall w₀ r).exists_bound_of_continuousOn (hDelta7.div_const (eval w₀ Δ)).continuousOn
  have D_one_pos : 0 < D := (norm_pos_iff.2 (div_ne_zero hDeltaNe17 hDeltaNe17)).trans_le (hD w₀ (mem_closedBall_self hrPos13.le))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin p → ℂ) → ℝ,
    ρ = fun w => exp ((r ^ 2)⁻¹ * ∑ i, ‖w i - w₀ i‖ ^ 2) * ‖eval w Δ / eval w₀ Δ‖ ^ D⁻¹ := ⟨_, rfl⟩
  have rhoNorm : Continuous ρ := by
    rw [hρ]
    exact Continuous.mul (by fun_prop) ((hDelta7.div_const _).norm.rpow_const fun _ => Or.inr (inv_pos.2 D_one_pos).le)
  have hRhoPositive : ∀ w, 0 ≤ ρ w := fun w => by rw [hρ]; positivity
  have hRhoEval3 : ∀ w, eval w Δ = 0 → ρ w = 0 := fun w h => by simp [hρ, h, D_one_pos.ne']
  have rho4 : ρ w₀ = 1 := by simp [hρ, hDeltaNe17]
  have hRhoBound10 : ∀ w ∈ ball w₀ r, ρ w ≤ exp p * exp 1 := fun w hw => by
    rw [hρ]
    refine mul_le_mul (exp_le_exp.2 ?_) ((rpow_le_rpow (norm_nonneg _) (hD w (ball_subset_closedBall hw))
      (inv_pos.2 D_one_pos).le).trans ?_) (by positivity) (exp_pos _).le
    · rw [inv_mul_le_iff₀ (by positivity)]
      refine (Finset.sum_le_sum (g := fun _ => r ^ 2) fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_pi_norm (w - w₀) i).trans (mem_ball_iff_norm.1 hw).le) 2).trans (le_of_eq ?_)
      simp [mul_comm]
    · rw [rpow_def_of_pos D_one_pos, exp_le_exp, mul_inv_le_iff₀ D_one_pos, one_mul]
      exact (log_le_sub_one_of_pos D_one_pos).trans (by linarith)
  have v0 : 0 < v w₀ := (hWitness w₀ (mem_ball_self hrPos13) hDeltaNe17).2.1
  have hEtaPos : 0 < v w₀ / 2 := half_pos v0
  have hG7 : ∀ y, 0 < max (v y * ρ y) (v w₀ / 2) := fun y => lt_max_of_lt_right hEtaPos
  have Gc : ∀ y ∈ ball w₀ r, ContinuousAt (fun y => max (v y * ρ y) (v w₀ / 2)) y := fun y hy => by
    refine Tendsto.max (?_ : ContinuousAt (fun y => v y * ρ y) y) tendsto_const_nhds
    by_cases h : eval y Δ = 0
    · have l : Tendsto (fun w => B * ρ w) (𝓝 y) (𝓝 (B * ρ y)) := (rhoNorm.continuousAt.const_mul B).tendsto
      rw [hRhoEval3 y h, mul_zero] at l
      rw [ContinuousAt, hRhoEval3 y h, mul_zero]
      refine squeeze_zero' ?_ ?_ l <;> filter_upwards [isOpen_ball.mem_nhds hy] with w hw <;> by_cases k : eval w Δ = 0
      · rw [hRhoEval3 w k, mul_zero]
      · exact mul_nonneg (hWitness w hw k).2.1.le (hRhoPositive w)
      · rw [hRhoEval3 w k, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hWitness w hw k).2.2.1 (hRhoPositive w)
    · exact (hWitness y hy h).1.mul rhoNorm.continuousAt
  have LatticeInputIndex : max (v w₀ * ρ w₀) (v w₀ / 2) = v w₀ := by rw [rho4, mul_one, max_eq_left (half_le_self v0.le)]
  have k := H _ hG7 fun y hy => ⟨Gc y hy, fun z => by
    have e0 : y + (0 : ℂ) • z = y := by rw [zero_smul, add_zero]
    rcases le_total (v y * ρ y) (v w₀ / 2) with h | h
    · exact logSupport_of_le (curvatureBound_const hEtaPos) le_rfl (by rw [e0, max_eq_right h]) fun t => le_max_right _ _
    · have n : eval y Δ ≠ 0 := fun e => not_lt.2 h (by rwa [hRhoEval3 y e, mul_zero])
      have hAnalytic2 : AnalyticAt ℂ (fun t : ℂ => eval (y + t • z) Δ / eval w₀ Δ) 0 :=
        ((AnalyticOnNhd.eval_mvPolynomial Δ _ (mem_univ _)).comp (f := fun t : ℂ => y + t • z)
          (analyticAt_const.add (analyticAt_id.smul analyticAt_const))).div_const
      have s := smul ((hWitness y hy n).2.2.2 z) (smul (curvatureBound_gaussian (r ^ 2)⁻¹ (y - w₀) z)
        (curvatureBound_norm_pow hAnalytic2 (by rw [e0]; exact div_ne_zero n hDeltaNe17) D⁻¹))
      have e : ∀ t : ℂ, exp ((r ^ 2)⁻¹ * ∑ i, ‖(y - w₀) i + t * z i‖ ^ 2) * ‖eval (y + t • z) Δ / eval w₀ Δ‖ ^ D⁻¹ =
          ρ (y + t • z) := fun t => by
        simp only [hρ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_sub_right_comm]
      simp only [e] at s
      refine logSupport_of_le s ?_ (by rw [e0, max_eq_left h]) fun t => le_max_left _ _
      have k1_2 : K ≤ (r ^ 2)⁻¹ := by rwa [← one_div, le_div_iff₀ (by positivity)]
      have k2 := mul_le_mul k1_2 (norm_sq_le_sum_norm_sq10 z) (sq_nonneg _) (by positivity)
      linarith⟩
  have HasLinkedLocalExpansion : ContinuousOn (fun y => max (v y * ρ y) (v w₀ / 2)) (ball w₀ r) := fun y hy => (Gc y hy).continuousWithinAt
  have m := mean2 (a := v w₀) HasLinkedLocalExpansion fun z hz => hEvenMomentLe v0 (fun _ => hG7 _)
    (HasLinkedLocalExpansion.comp (f := fun ζ : ℂ => w₀ + ζ • z) (by fun_prop) fun ζ hζ => add_smul_mem_ball2 w₀ (by simpa using le_of_eq hζ) hz)
    (by have := k z hz; rwa [LatticeInputIndex] at this)
  have ms : MeasurableSet {w : Fin p → ℂ | eval w Δ ≠ 0} := (isOpen_ne_fun hDelta7 continuous_const).measurableSet
  have up : ∫⁻ w in ball w₀ r, ‖max (v w * ρ w) (v w₀ / 2)‖ₑ ≤ ENNReal.ofReal (v w₀ / 2) * volume (ball w₀ r) +
      ENNReal.ofReal (exp p * exp 1) * ∫⁻ w in {w ∈ ball w₀ r | eval w Δ ≠ 0}, ENNReal.ofReal (v w) := by
    have e : {w ∈ ball w₀ r | eval w Δ ≠ 0} = {w : Fin p → ℂ | eval w Δ ≠ 0} ∩ ball w₀ r := inter_comm _ _
    rw [e, ← Measure.restrict_restrict ms, ← lintegral_indicator ms, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← setLIntegral_const, ← lintegral_add_left measurable_const]
    refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
    rw [Real.enorm_of_nonneg (hG7 w).le]
    by_cases h : eval w Δ = 0
    · rw [hRhoEval3 w h, mul_zero, max_eq_right hEtaPos.le]
      exact le_self_add
    · have := (hWitness w hw h).2.1
      rw [indicator_of_mem (show w ∈ {w : Fin p → ℂ | eval w Δ ≠ 0} from h), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add hEtaPos.le (by positivity)]
      have b := mul_le_mul_of_nonneg_left (hRhoBound10 w hw) this.le
      exact ENNReal.ofReal_le_ofReal (max_le (by linarith) (le_add_of_nonneg_right (by positivity)))
  have fin : ENNReal.ofReal (v w₀ / 2) * volume (ball w₀ r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hh : ENNReal.ofReal (v w₀) = ENNReal.ofReal (v w₀ / 2) + ENNReal.ofReal (v w₀ / 2) := by
    rw [← ENNReal.ofReal_add hEtaPos.le hEtaPos.le, add_halves]
  have rho_inv_mul_rho := m.trans up
  rw [hh, add_mul, ENNReal.add_le_add_iff_left fin] at rho_inv_mul_rho
  have volume3 : ENNReal.ofReal (r ^ (2 * p)) ≤ volume (ball w₀ r) := by
    rw [volume_pi_ball w₀ hrPos13, pow_mul, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hrPos13.le]
    simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine pow_le_pow_left' (le_mul_of_one_le_right' ?_) p
    rw [ENNReal.one_le_coe_iff, ← NNReal.coe_le_coe]
    exact (by norm_num : (1 : ℝ) ≤ 3).trans pi_gt_three.le
  rw [ENNReal.ofReal_mul v0.le, hh, add_mul, two_mul (exp p * exp 1), ENNReal.ofReal_add (by positivity) (by positivity),
    add_mul]
  exact add_le_add ((mul_le_mul_right volume3 _).trans rho_inv_mul_rho) ((mul_le_mul_right volume3 _).trans rho_inv_mul_rho)

end ProjectiveVarieties2.SubmeanVolumeBound
