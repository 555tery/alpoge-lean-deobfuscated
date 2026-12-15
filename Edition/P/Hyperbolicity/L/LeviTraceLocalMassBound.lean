/- Reading edition
Bounds the integral of the nonnegative Levi trace of a bounded C² function on a smaller
ball by a constant times its sup norm, using cutoff functions and integration by parts.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.LeviTraceMassBound

variable {n : ℕ}

private lemma eq_zero_of_not_mem_tsupport {β : Type} [Zero β] [TopologicalSpace β] {f : ComplexVec n → β} {x : ComplexVec n}
    (hx : x ∉ tsupport f) : f x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

private lemma continuous_mul_of_tsupport_subset2 {U : Set (ComplexVec n)} {ψ φ : ComplexVec n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Continuous (fun x => ψ x * φ x) :=
  ContinuousOn.continuous_of_tsupport_subset (hψ.continuousOn.mul hφ) hU
    ((tsupport_mul_subset_left).trans hs)

private lemma hasCompactSupport_of_support_subset {f g : ComplexVec n → ℝ} (hg : HasCompactSupport g)
    (h : Function.support f ⊆ tsupport g) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hg (isClosed_tsupport f) (closure_minimal h (isClosed_tsupport g))

private lemma integrable_mul_of_tsupport_subset {U : Set (ComplexVec n)} {ψ φ : ComplexVec n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (hPsiSupport2 : HasCompactSupport ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x * φ x) :=
  (continuous_mul_of_tsupport_subset2 hU hψ hφ hs).integrable_of_hasCompactSupport hPsiSupport2.mul_right

private lemma integral_cutoff_mul_hessian_eq {χ v : ComplexVec n → ℝ} {U : Set (ComplexVec n)} (hU : IsOpen U)
    (hχ : ContDiff ℝ 2 χ) (hChiSupport : HasCompactSupport χ) (hsU : tsupport χ ⊆ U)
    (hWitness : ContDiffOn ℝ 2 v U) (u : ComplexVec n) :
    ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, fderiv ℝ (fderiv ℝ χ) x u u * v x := by
  have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := hWitness.fderiv_of_isOpen hU (by norm_num)
  have hVSpec3 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
  have hWeightEq : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (hWitness.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have hDerivV : ∀ x ∈ U, HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x := fun x hx =>
    ((hv1.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  set g₁ : ComplexVec n → ℝ := fun x => fderiv ℝ v x u with hg₁
  have hDerivG : ∀ x ∈ U, HasFDerivAt g₁
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ v) x)) x := fun x hx =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (hDerivV x hx)
  have hgOneBound : ∀ x ∈ U, fderiv ℝ g₁ x u = fderiv ℝ (fderiv ℝ v) x u u := fun x hx => by
    rw [(hDerivG x hx).fderiv]; rfl
  have hContG : ContinuousOn g₁ U :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn hv1.continuousOn)
  have hContDerivG : ContinuousOn (fun x => fderiv ℝ g₁ x u) U := by
    have : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ v) x u u) U :=
      ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        (ContinuousLinearMap.apply ℝ (ComplexVec n →L[ℝ] ℝ) u).continuous).comp_continuousOn hVSpec3
    exact this.congr fun x hx => hgOneBound x hx
  have hEvalAux19 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hChiDeriv : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ.differentiable (by norm_num)) x
  set f₂ : ComplexVec n → ℝ := fun x => fderiv ℝ χ x u with hf₂
  have hDerivF2 : ∀ x, HasFDerivAt f₂
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ χ) x)) x := fun x =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((hEvalAux19.differentiable (by norm_num)) x).hasFDerivAt
  have hf₂' : ∀ x, fderiv ℝ f₂ x u = fderiv ℝ (fderiv ℝ χ) x u u := fun x => by
    rw [(hDerivF2 x).fderiv]; rfl
  have hContF : Continuous f₂ :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp hEvalAux19.continuous
  have hContSecond : Continuous (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (ComplexVec n →L[ℝ] ℝ) u).continuous).comp
      ((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have hSuppF : Function.support f₂ ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ χ x = 0 := eq_zero_of_not_mem_tsupport (fun h' => h (tsupport_fderiv_subset ℝ h'))
    simp [hf₂, this]
  have hTsuppF : tsupport f₂ ⊆ tsupport χ := closure_minimal hSuppF (isClosed_tsupport χ)
  have hCompactF : HasCompactSupport f₂ := hasCompactSupport_of_support_subset hChiSupport hSuppF
  have hSuppSecond : Function.support (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := eq_zero_of_not_mem_tsupport
      (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    simp [this]
  have hCompactSecond : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    hasCompactSupport_of_support_subset hChiSupport hSuppSecond
  have hTsuppSecond : tsupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ :=
    closure_minimal hSuppSecond (isClosed_tsupport χ)
  have hvc : ContinuousOn v U := hWitness.continuousOn
  have hContDerivV : ContinuousOn (fun x => fderiv ℝ v x u) U := hContG
  have pathRayCut : ∫ x, χ x * fderiv ℝ g₁ x u = -∫ x, fderiv ℝ χ x u * g₁ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_mul_of_tsupport_subset hU hContF hCompactF hContG (hTsuppF.trans hsU))
      (integrable_mul_of_tsupport_subset hU hχ.continuous hChiSupport hContDerivG hsU)
      (integrable_mul_of_tsupport_subset hU hχ.continuous hChiSupport hContG hsU)
      (fun x _ => hChiDeriv x)
      (fun x hx => (hDerivG x (hsU hx)).differentiableAt)
  have hEstimate21 : ∫ x, f₂ x * fderiv ℝ v x u = -∫ x, fderiv ℝ f₂ x u * v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (by
        have := integrable_mul_of_tsupport_subset hU hContSecond hCompactSecond hvc (hTsuppSecond.trans hsU)
        exact this.congr (Eventually.of_forall fun x => by simp only [hf₂' x]))
      (integrable_mul_of_tsupport_subset hU hContF hCompactF hContDerivV (hTsuppF.trans hsU))
      (integrable_mul_of_tsupport_subset hU hContF hCompactF hvc (hTsuppF.trans hsU))
      (fun x _ => (hDerivF2 x).differentiableAt)
      (fun x hx => hWeightEq x (hsU (hTsuppF hx)))
  have lhs : ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, χ x * fderiv ℝ g₁ x u := by
    congr 1; funext x
    by_cases hx : x ∈ U
    · rw [hgOneBound x hx]
    · have : χ x = 0 := eq_zero_of_not_mem_tsupport (fun h => hx (hsU h))
      simp [this]
  rw [lhs, pathRayCut]
  change -∫ x, f₂ x * fderiv ℝ v x u = _
  rw [hEstimate21, neg_neg]
  congr 1; funext x; rw [hf₂' x]

theorem exists_leviTrace_integral_bound {n : ℕ} (y₀ : ComplexVec n) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (b : ℝ) (v : ComplexVec n → ℝ), (∀ y ∈ ball y₀ r₂, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball y₀ r₂, |v y| ≤ b) → (∀ y ∈ ball y₀ r₂, 0 ≤ leviTrace v y) →
        ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (leviTrace v y) ≤ ENNReal.ofReal b * C := by
  let χ : ContDiffBump y₀ := ⟨r₁, (r₁ + r₂) / 2, h₁, by linarith⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have hChiSupport : HasCompactSupport χ := χ.hasCompactSupport
  set U : Set (ComplexVec n) := ball y₀ r₂ with hUDef2
  have hU : IsOpen U := isOpen_ball
  have hsU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by simp [χ]; linarith)
  set Q : (ComplexVec n → ℝ) → ComplexVec n → ComplexVec n → ℝ := fun f x u => fderiv ℝ (fderiv ℝ f) x u u with hQ
  have hStepError : ∀ (f : ComplexVec n → ℝ) x, leviTrace f x = ∑ j, (Q f x (restrictToVar j) + Q f x (I • restrictToVar j)) / 4 := by
    intro f x; rfl
  set T : ComplexVec n → ℝ := leviTrace χ with hT
  have hSecondCont : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hContQ : ∀ u, Continuous (fun x => Q χ x u) := fun u =>
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (ComplexVec n →L[ℝ] ℝ) u).continuous).comp hSecondCont
  have hCountBound : Continuous T := by
    have : T = fun x => ∑ j, (Q χ x (restrictToVar j) + Q χ x (I • restrictToVar j)) / 4 := funext fun x => hStepError χ x
    rw [this]
    exact continuous_finsetSum _ fun j _ => ((hContQ _).add (hContQ _)).div_const _
  have hT0 : ∀ x, x ∉ tsupport χ → T x = 0 := by
    intro x hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := eq_zero_of_not_mem_tsupport
      (fun h' => hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    rw [hT, hStepError]; simp [hQ, this]
  have hTs : Function.support T ⊆ tsupport χ := fun x hx => by
    by_contra h; exact hx (hT0 x h)
  have hCompactT : HasCompactSupport T := hasCompactSupport_of_support_subset hChiSupport hTs
  have hTsuppT : tsupport T ⊆ U := (closure_minimal hTs (isClosed_tsupport χ)).trans hsU
  refine ⟨ENNReal.ofReal (∫ x, |T x|), ENNReal.ofReal_ne_top, ?_⟩
  intro b v hWitness hb hnn
  have hNonneg6 : 0 ≤ b := (abs_nonneg _).trans (hb y₀ (mem_ball_self (h₁.trans h₁₂)))
  have hvU : ContDiffOn ℝ 2 v U := fun x hx => (hWitness x hx).contDiffWithinAt
  have hvc : ContinuousOn v U := hvU.continuousOn
  have hQAux2 : ∀ u, ContinuousOn (fun x => Q v x u) U := fun u => by
    have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := hvU.fderiv_of_isOpen hU (by norm_num)
    have hVSpec3 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
      (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
    exact ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (ComplexVec n →L[ℝ] ℝ) u).continuous).comp_continuousOn hVSpec3
  have hRegularity : ∀ u, Integrable (fun x => χ x * Q v x u) := fun u =>
    integrable_mul_of_tsupport_subset hU hχ.continuous hChiSupport (hQAux2 u) hsU
  have hRegularity5 : ∀ u, Integrable (fun x => Q χ x u * v x) := fun u => by
    have hsu : Function.support (fun x => Q χ x u) ⊆ tsupport χ := by
      intro x hx
      by_contra h
      apply hx
      have : fderiv ℝ (fderiv ℝ χ) x = 0 := eq_zero_of_not_mem_tsupport
        (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
      simp [hQ, this]
    exact integrable_mul_of_tsupport_subset hU (hContQ u) (hasCompactSupport_of_support_subset hChiSupport hsu) hvc
      ((closure_minimal hsu (isClosed_tsupport χ)).trans hsU)
  have hIntByParts : ∀ u, ∫ x, χ x * Q v x u = ∫ x, Q χ x u * v x := fun u =>
    integral_cutoff_mul_hessian_eq hU hχ hChiSupport hsU hvU u
  have hRatioPowLeQ : (fun x => χ x * leviTrace v x) =
      fun x => ∑ j, (χ x * Q v x (restrictToVar j) + χ x * Q v x (I • restrictToVar j)) / 4 := by
    funext x; rw [hStepError, Finset.mul_sum]; congr 1; funext j; ring
  have hErrorLe7 : (fun x => T x * v x) =
      fun x => ∑ j, (Q χ x (restrictToVar j) * v x + Q χ x (I • restrictToVar j) * v x) / 4 := by
    funext x; rw [hT, hStepError, Finset.sum_mul]; congr 1; funext j; ring
  have hint : Integrable (fun x => χ x * leviTrace v x) := by
    rw [hRatioPowLeQ]
    exact integrable_finsetSum _ fun j _ => ((hRegularity _).add (hRegularity _)).div_const _
  have hIntegrable18 : Integrable (fun x => T x * v x) := by
    rw [hErrorLe7]
    exact integrable_finsetSum _ fun j _ => ((hRegularity5 _).add (hRegularity5 _)).div_const _
  have heq : ∫ x, χ x * leviTrace v x = ∫ x, T x * v x := by
    have one_le_I_two : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (χ x * Q v x (restrictToVar j) + χ x * Q v x (I • restrictToVar j)) / 4) :=
      fun j _ => ((hRegularity _).add (hRegularity _)).div_const _
    have alpha_add_three_le_two_pow_I_two : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (Q χ x (restrictToVar j) * v x + Q χ x (I • restrictToVar j) * v x) / 4) :=
      fun j _ => ((hRegularity5 _).add (hRegularity5 _)).div_const _
    rw [hRatioPowLeQ, hErrorLe7, integral_finsetSum _ one_le_I_two, integral_finsetSum _ alpha_add_three_le_two_pow_I_two]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_div, integral_add (hRegularity _) (hRegularity _),
      integral_add (hRegularity5 _) (hRegularity5 _), hIntByParts, hIntByParts]
  have hnn' : ∀ x, 0 ≤ χ x * leviTrace v x := by
    intro x
    by_cases hx : x ∈ U
    · exact mul_nonneg (χ.nonneg' x) (hnn x hx)
    · have : χ x = 0 := eq_zero_of_not_mem_tsupport (fun h => hx (hsU h))
      simp [this]
  have hbound : ∫ x, T x * v x ≤ ∫ x, |T x| * b := by
    refine integral_mono hIntegrable18 ((hCountBound.abs.integrable_of_hasCompactSupport hCompactT.abs).mul_const b) ?_
    intro x
    by_cases hx : x ∈ U
    · calc T x * v x ≤ |T x * v x| := le_abs_self _
        _ = |T x| * |v x| := abs_mul _ _
        _ ≤ |T x| * b := mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
    · have : T x = 0 := hT0 x (fun h => hx (hsU h))
      simp [this]
  calc ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (leviTrace v y)
      = ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (χ y * leviTrace v y) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    _ ≤ ∫⁻ y, ENNReal.ofReal (χ y * leviTrace v y) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, χ y * leviTrace v y) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn')).symm
    _ ≤ ENNReal.ofReal (∫ x, |T x| * b) := by rw [heq]; exact ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal b * ENNReal.ofReal (∫ x, |T x|) := by
        rw [integral_mul_const, mul_comm, ENNReal.ofReal_mul hNonneg6]

end ArithmeticCore.Hyperbolic2.LeviTraceMassBound
