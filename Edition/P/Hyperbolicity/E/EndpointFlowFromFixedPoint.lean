/- Reading edition
Evaluates fixed-point solutions at the time-one endpoint, shows rescaling the parameter
reparametrizes time, and deduces that the endpoint map is differentiable with derivative
given by the polynomial field.
-/

import P.Hyperbolicity.P.PolynomialPicardOperator

noncomputable section

open Set Filter Topology intervalIntegral MeasureTheory

namespace ArithmeticCore.Hyperbolic2.Log2.EndpointFlow

variable {N R : ℕ}

private def endpointOne : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

private def endpointValue (X : ComplexVec N × ComplexVec R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))) (p : ComplexVec N × ComplexVec R) : ComplexVec N :=
  fun l => X p l endpointOne

private def evalEndpointCLM : (Fin N → C(Icc (0 : ℝ) 1, ℂ)) →L[ℂ] ComplexVec N :=
  ContinuousLinearMap.pi fun l => (ContinuousMap.evalCLM (R := ℂ) endpointOne).comp (ContinuousLinearMap.proj l)

private theorem shiftedDetExpansion_smul (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (z : ComplexVec N) (a : ℂ) (c : ComplexVec R) :
    evalFieldCombination F z (a • c) = a • evalFieldCombination F z c := by
  funext l
  simp [evalFieldCombination, Finset.mul_sum, mul_assoc]

private theorem continuous_shiftedDetExpansion (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : ComplexVec R) :
    Continuous fun z : ComplexVec N => evalFieldCombination F z c :=
  continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval (F i l))

private theorem mul_mem_unitInterval {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

section Family

variable {F : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {T ρ : ℝ}
  {X : ComplexVec N × ComplexVec R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))}

private theorem fixedPoint_rescale_endpoint
    (hX : ∀ (y : ComplexVec N) (c : ComplexVec R), ‖y‖ < T → ‖c‖ < ρ →
      PolynomialPicardOperator.picardOperator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → PolynomialPicardOperator.picardOperator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (PolynomialPicardOperator.picardOperator F (y, c)) (Metric.ball 0 (T + 1)))
    {y : ComplexVec N} {w : ComplexVec R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (l : Fin N) :
    X (y, (s : ℂ) • w) l endpointOne = X (y, w) l ⟨s, hs⟩ := by
  obtain ⟨hfix, hnorm, -, -⟩ := hX y w hy hw
  generalize hxDef : X (y, w) = x at hfix hnorm ⊢
  let sc : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun τ => ⟨s * τ, mul_nonneg hs.1 τ.2.1, (mul_mem_unitInterval hs τ.2).2⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let z : Fin N → C(Icc (0 : ℝ) 1, ℂ) := fun m => (x m).comp sc
  have hT : 0 ≤ T + 1 := (norm_nonneg _).trans hnorm.le
  have hz : ‖z‖ ≤ T + 1 := by
    refine (pi_norm_le_iff_of_nonneg hT).2 fun m => (ContinuousMap.norm_le _ hT).2 fun τ => ?_
    exact (ContinuousMap.norm_coe_le_norm (x m) (sc τ)).trans ((norm_le_pi_norm x m).trans hnorm.le)
  have hNormLt10 : ‖(s : ℂ) • w‖ < ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hw
  have hfz : PolynomialPicardOperator.picardOperator F (y, (s : ℂ) • w) z = z := by
    funext m
    ext τ
    rw [PolynomialPicardOperator.picard_operator_apply]
    have hZEq : z m τ = x m ⟨s * τ, mul_nonneg hs.1 τ.2.1, (mul_mem_unitInterval hs τ.2).2⟩ := rfl
    rw [hZEq, ← hfix, PolynomialPicardOperator.picard_operator_apply]
    congr 1
    simp only
    have key := smul_integral_comp_mul_left (a := 0) (b := (τ : ℝ))
      (f := fun u => evalFieldCombination F (fun m => x m (projIcc 0 1 zero_le_one u)) w m) s
    rw [mul_zero] at key
    rw [← key, ← intervalIntegral.integral_smul]
    refine integral_congr fun σ hσ => ?_
    rw [uIcc_of_le τ.2.1] at hσ
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans τ.2.2⟩
    have hMulMemIcc : s * σ ∈ Icc (0 : ℝ) 1 := mul_mem_unitInterval hs hσ1
    have hPointEq : (fun m => z m (projIcc 0 1 zero_le_one σ)) = fun m => x m (projIcc 0 1 zero_le_one (s * σ)) := by
      funext m
      rw [projIcc_of_mem _ hσ1, projIcc_of_mem _ hMulMemIcc]
      rfl
    simp only [hPointEq, shiftedDetExpansion_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  have := (hX y _ hy hNormLt10).2.2.1 z hz hfz
  rw [← this]
  show x l (sc endpointOne) = x l ⟨s, hs⟩
  congr 1
  exact Subtype.ext (mul_one s)

private theorem endpointValue_smul_eq
    (hX : ∀ (y : ComplexVec N) (c : ComplexVec R), ‖y‖ < T → ‖c‖ < ρ →
      PolynomialPicardOperator.picardOperator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → PolynomialPicardOperator.picardOperator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (PolynomialPicardOperator.picardOperator F (y, c)) (Metric.ball 0 (T + 1)))
    {y : ComplexVec N} {w : ComplexVec R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    endpointValue X (y, (s : ℂ) • w) = fun l => X (y, w) l (projIcc 0 1 zero_le_one s) := by
  funext l
  rw [projIcc_of_mem _ hs]
  exact fixedPoint_rescale_endpoint hX hy hw s hs l

private theorem hasDerivAt_endpointValue
    (hX : ∀ (y : ComplexVec N) (c : ComplexVec R), ‖y‖ < T → ‖c‖ < ρ →
      PolynomialPicardOperator.picardOperator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → PolynomialPicardOperator.picardOperator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (PolynomialPicardOperator.picardOperator F (y, c)) (Metric.ball 0 (T + 1)))
    {y : ComplexVec N} {w : ComplexVec R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => endpointValue X (y, (s : ℂ) • w)) (evalFieldCombination F (endpointValue X (y, (s₀ : ℂ) • w)) w) s₀ := by
  obtain ⟨hfix, -, -, -⟩ := hX y w hy hw
  let f : Fin N → ℝ → ℂ := fun l u => evalFieldCombination F (fun m => X (y, w) m (projIcc 0 1 zero_le_one u)) w l
  have hf : ∀ l, Continuous (f l) := fun l =>
    (continuous_apply l).comp ((continuous_shiftedDetExpansion F w).comp
      (continuous_pi fun m => (X (y, w) m).continuous.comp continuous_projIcc))
  have heq : (fun s : ℝ => endpointValue X (y, (s : ℂ) • w)) =ᶠ[𝓝 s₀] fun s => fun l => y l + ∫ u in (0 : ℝ)..s, f l u := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    rw [endpointValue_smul_eq hX hy hw s (Ioo_subset_Icc_self hs)]
    funext l
    rw [← hfix, PolynomialPicardOperator.picard_operator_apply, projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
  have hd : HasDerivAt (fun s : ℝ => fun l => y l + ∫ u in (0 : ℝ)..s, f l u) (fun l => f l s₀) s₀ :=
    hasDerivAt_pi.2 fun l => ((hf l).integral_hasStrictDerivAt 0 s₀).hasDerivAt.const_add (y l)
  have hCoeffEq : (fun l => f l s₀) = evalFieldCombination F (endpointValue X (y, (s₀ : ℂ) • w)) w := by
    rw [endpointValue_smul_eq hX hy hw s₀ (Ioo_subset_Icc_self hs₀)]
  rw [← hCoeffEq]
  exact hd.congr_of_eventuallyEq heq

end Family

theorem endpoint_flow_properties (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ) (hρ : 0 < ρ)
    (X : ComplexVec N × ComplexVec R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : ComplexVec N) (c : ComplexVec R), ‖y‖ < T → ‖c‖ < ρ →
      PolynomialPicardOperator.picardOperator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → PolynomialPicardOperator.picardOperator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (PolynomialPicardOperator.picardOperator F (y, c)) (Metric.ball 0 (T + 1)))
    (han : ∀ (y : ComplexVec N) (c : ComplexVec R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ X (y, c)) :
    (∀ y : ComplexVec N, ‖y‖ < T → (fun l => X (y, 0) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) = y) ∧
    ∀ (y : ComplexVec N) (c : ComplexVec R) (t : ℂ), ‖y‖ < T → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => fun l => X (y, s • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩)
        (evalFieldCombination F (fun l => X (y, t • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) c) t := by
  have hE : ∀ (y : ComplexVec N) (c : ComplexVec R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ (endpointValue X) (y, c) := fun y c hy hc =>
    (evalEndpointCLM.analyticAt _).comp (han y c hy hc)
  refine ⟨fun y hy => ?_, fun y c t hy htc => ?_⟩
  · have h0 : ‖(0 : ComplexVec R)‖ < ρ := by simpa using hρ
    funext l
    obtain ⟨hfix, -⟩ := hX y 0 hy h0
    rw [← hfix, PolynomialPicardOperator.picard_operator_apply]
    simp [evalFieldCombination]
  have hchain : ∀ t : ℂ, ‖t • c‖ < ρ →
      HasDerivAt (fun s : ℂ => endpointValue X (y, s • c)) (fderiv ℂ (endpointValue X) (y, t • c) (0, c)) t := by
    intro t ht
    have hDeriv36 : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : ComplexVec N), c) t := by
      simpa using (hasDerivAt_const t y).prodMk ((hasDerivAt_id t).smul_const c)
    exact (hE y _ hy ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t hDeriv36
  have hLocalEstimate11 : ∀ w : ComplexVec R, ‖w‖ < ρ → ∀ s₀ ∈ Ioo (0 : ℝ) 1,
      fderiv ℂ (endpointValue X) (y, (s₀ : ℂ) • w) (0, w) = evalFieldCombination F (endpointValue X (y, (s₀ : ℂ) • w)) w := by
    intro w hw s₀ hs₀
    have hNormLt10 : ‖(s₀ : ℂ) • w‖ < ρ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs₀.2.le) hw
    have hDeriv36 : HasDerivAt (fun s : ℝ => (y, (s : ℂ) • w)) ((0 : ComplexVec N), w) s₀ := by
      simpa using (hasDerivAt_const s₀ y).prodMk (((hasDerivAt_id s₀).ofReal_comp).smul_const w)
    have h1 := ((hE y _ hy hNormLt10).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s₀ hDeriv36
    exact h1.unique (hasDerivAt_endpointValue hX hy hw hs₀)
  have hSmallScale : ∀ t : ℂ, t ≠ 0 → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => endpointValue X (y, s • c)) (evalFieldCombination F (endpointValue X (y, t • c)) c) t := by
    intro t ht htc
    have hNormLtRho : ‖t • c‖ < ρ := htc.trans (half_lt_self hρ)
    refine (hchain t hNormLtRho).congr_deriv ?_
    have hw : ‖((2 : ℂ) * t) • c‖ < ρ := by
      rw [← smul_smul, norm_smul]
      norm_num
      linarith
    have hHalfSmul : (((1 / 2 : ℝ) : ℂ)) • (((2 : ℂ) * t) • c) = t • c := by
      rw [smul_smul]; congr 1; push_cast; ring
    have h := hLocalEstimate11 _ hw (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hHalfSmul, shiftedDetExpansion_smul] at h
    have hPairSmul : ((0 : ComplexVec N), ((2 : ℂ) * t) • c) = ((2 : ℂ) * t) • ((0 : ComplexVec N), c) := by simp
    rw [hPairSmul, map_smul] at h
    exact smul_right_injective _ (mul_ne_zero two_ne_zero ht) h
  by_cases ht : t = 0
  · subst ht
    set G := fun s : ℂ => endpointValue X (y, s • c) with hG
    have hZeroNormLt : ‖(0 : ℂ) • c‖ < ρ := by simpa using hρ
    have hGAnalytic : AnalyticAt ℂ G 0 := by
      have hDeriv36 : AnalyticAt ℂ (fun s : ℂ => (y, s • c)) 0 :=
        analyticAt_const.prod (analyticAt_id.smul analyticAt_const)
      have hcomp : G = endpointValue X ∘ fun s : ℂ => (y, s • c) := rfl
      rw [hcomp]
      exact (hE y _ hy hZeroNormLt).comp_of_eq hDeriv36 (by simp)
    have hDerivTendsto : Tendsto (deriv G) (𝓝[≠] 0) (𝓝 (deriv G 0)) :=
      hGAnalytic.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hShiftTendsto : Tendsto (fun s => evalFieldCombination F (G s) c) (𝓝[≠] 0) (𝓝 (evalFieldCombination F (G 0) c)) :=
      ((continuous_shiftedDetExpansion F c).continuousAt.comp hGAnalytic.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hEventuallySmall : ∀ᶠ s : ℂ in 𝓝 0, ‖s • c‖ < ρ / 2 := by
      have hcont : Continuous fun s : ℂ => ‖s • c‖ := (continuous_id.smul continuous_const).norm
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hρ))
    have heq : deriv G =ᶠ[𝓝[≠] 0] fun s => evalFieldCombination F (G s) c := by
      filter_upwards [nhdsWithin_le_nhds hEventuallySmall, self_mem_nhdsWithin] with s hs hs0
      exact (hSmallScale s hs0 hs).deriv
    have hD : deriv G 0 = evalFieldCombination F (G 0) c := tendsto_nhds_unique (hDerivTendsto.congr' heq) hShiftTendsto
    have := hchain 0 hZeroNormLt
    rw [this.deriv.symm.trans hD] at this
    exact this
  · exact hSmallScale t ht htc

end ArithmeticCore.Hyperbolic2.Log2.EndpointFlow
