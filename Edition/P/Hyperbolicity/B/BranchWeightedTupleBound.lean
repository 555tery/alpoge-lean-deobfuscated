/- Reading edition
Combines ∂̄ linearity, a Cauchy–Schwarz bound, and a Levi lower bound for l·log(1+‖tail‖²)
to give a weighted tuple estimate for test functions lifted along a root branch.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.BranchWeightedTupleBound
open ArithmeticCore.Hyperbolic2
variable {n : ℕ}

private def tailCLM : ComplexVec (n + 1) →L[ℂ] ComplexVec n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private lemma coe_tailCLM : ⇑(tailCLM : ComplexVec (n + 1) →L[ℂ] ComplexVec n) = Fin.tail := rfl

private lemma coe_tailCLM_restrictScalars :
    ⇑((tailCLM : ComplexVec (n + 1) →L[ℂ] ComplexVec n).restrictScalars ℝ) = Fin.tail := rfl

private lemma contDiff_normSq8 {m : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (normSq2 : ComplexVec m → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma dbar_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v w : E) :
    wirtingerDbar g y (v + w) = wirtingerDbar g y v + wirtingerDbar g y w := by
  simp only [wirtingerDbar, smul_add, map_add]; ring

private lemma dbar_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v : E) (c : ℂ) :
    wirtingerDbar g y (c • v) = (starRingEnd ℂ) c * wirtingerDbar g y v := by
  have h1 : c • v = c.re • v + c.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : I • c • v = (-c.im) • v + c.re • (I • v) := by
    rw [← mul_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    have : I * (↑c.re + ↑c.im * I) = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hc : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  set D := fderiv ℝ g y
  have e1 : D (c • v) = c.re • D v + c.im • D (I • v) := by
    rw [h1, D.map_add, D.map_smul, D.map_smul]
  have e2 : D (I • c • v) = (-c.im) • D v + c.re • D (I • v) := by
    rw [h2, D.map_add, D.map_smul, D.map_smul]
  simp only [wirtingerDbar]
  rw [e1, e2, hc]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (↑c.im * D (I • v) / 2) * Complex.I_sq

private lemma dbar_zero2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y : E) :
    wirtingerDbar g y 0 = 0 := by
  simp [wirtingerDbar]

private lemma dbar_eq_sum_basis {m : ℕ} (g : ComplexVec m → ℂ) (y v : ComplexVec m) :
    wirtingerDbar g y v = ∑ j, (starRingEnd ℂ) (v j) * wirtingerDbar g y (restrictToVar j) := by
  have hBasisExpand : v = ∑ j, v j • restrictToVar j := by
    ext i; simp [restrictToVar, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hBasisExpand]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [dbar_zero2]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dbar_add, dbar_smul, ih]

private lemma norm_sq_sum_mul_le {m : ℕ} (a b : Fin m → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma norm_sq_dbar_le {m : ℕ} (g : ComplexVec m → ℂ) (y v : ComplexVec m) :
    ‖wirtingerDbar g y v‖ ^ 2 ≤ (normSq2 fun j => wirtingerDbar g y (restrictToVar j)) * normSq2 v := by
  rw [dbar_eq_sum_basis]
  refine (norm_sq_sum_mul_le _ _).trans (le_of_eq ?_)
  simp only [normSq2, Complex.norm_conj]; ring


private lemma hasDerivAt_mul_log_one_add (l : ℝ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => l * Real.log (1 + y)) (l * (1 / (1 + x))) x :=
  (((hasDerivAt_id' x).const_add 1).log hx.ne').const_mul l

private lemma deriv_mul_log_one_add (l : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y => l * Real.log (1 + y)) x = l * (1 / (1 + x)) ∧
      deriv (deriv fun y => l * Real.log (1 + y)) x = l * (-1 / (1 + x) ^ 2) := by
  refine ⟨(hasDerivAt_mul_log_one_add l (by linarith)).deriv, ?_⟩
  have he : (deriv fun y => l * Real.log (1 + y)) =ᶠ[𝓝 x] fun y => l * (1 + y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < x by linarith)] with y hy
    rw [(hasDerivAt_mul_log_one_add l (by linarith [mem_Ioi.mp hy])).deriv, one_div]
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id' x).const_add 1).inv (by linarith : (1 : ℝ) + x ≠ 0)).const_mul l
  exact h.deriv

private lemma levi_log_one_add_sq_norm_ge (hL : leviFormCalculus) {l : ℝ} (hl : 0 < l) (q v : ComplexVec (n + 1)) :
    l * normSq2 (Fin.tail v) / (1 + normSq2 (Fin.tail q)) ^ 2 ≤
      leviForm2 (fun q => l * Real.log (1 + normSq2 (Fin.tail q))) q v := by
  obtain ⟨-, h2, h3, h4⟩ := hL
  have hN : 0 ≤ normSq2 (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
  have hV : 0 ≤ normSq2 (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
  have hContDiffNormSq : ContDiff ℝ 2 (fun q : ComplexVec (n + 1) => normSq2 (Fin.tail q)) :=
    contDiff_normSq8.comp (tailCLM.restrictScalars ℝ).contDiff
  have hDerivNormSq : leviForm2 (fun q : ComplexVec (n + 1) => normSq2 (Fin.tail q)) q v = normSq2 (Fin.tail v) := by
    have han : AnalyticAt ℂ (Fin.tail : ComplexVec (n + 1) → ComplexVec n) q := by
      rw [← coe_tailCLM]; exact tailCLM.analyticAt q
    have := h2 (ComplexVec (n + 1)) (ComplexVec n) normSq2 Fin.tail q v contDiff_normSq8.contDiffAt han
    rw [show (fun q : ComplexVec (n + 1) => normSq2 (Fin.tail q)) = normSq2 ∘ Fin.tail from rfl, this]
    rw [show fderiv ℂ (Fin.tail : ComplexVec (n + 1) → ComplexVec n) q = tailCLM by
      rw [← coe_tailCLM]; exact tailCLM.fderiv]
    exact (h4 n _ _).1
  have hComplexDeriv : exists_conjugating (fun z : ComplexVec (n + 1) => ((normSq2 (Fin.tail z) : ℝ) : ℂ)) q v = star (Fin.tail q) ⬝ᵥ Fin.tail v := by
    have hG : DifferentiableAt ℝ (fun z : ComplexVec n => (normSq2 z : ℂ)) (Fin.tail q) :=
      Complex.ofRealCLM.differentiableAt.comp _ (contDiff_normSq8 (k := 1)).differentiable_one.differentiableAt
    have hfd := fderiv_comp q hG ((tailCLM.restrictScalars ℝ).differentiableAt)
    rw [show fderiv ℝ (Fin.tail : ComplexVec (n + 1) → ComplexVec n) q = tailCLM.restrictScalars ℝ by
      rw [← coe_tailCLM_restrictScalars]; exact (tailCLM.restrictScalars ℝ).fderiv] at hfd
    have := (h4 n (Fin.tail q) (Fin.tail v)).2
    simp only [exists_conjugating] at this ⊢
    erw [hfd]
    exact this
  have hContDiffLog : ContDiffAt ℝ 2 (fun x => l * Real.log (1 + x)) (normSq2 (Fin.tail q)) :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by positivity))
  have hχ := h3 (ComplexVec (n + 1)) (fun x => l * Real.log (1 + x)) (fun q => normSq2 (Fin.tail q)) q v
    hContDiffNormSq.contDiffAt hContDiffLog
  obtain ⟨hDerivLog, hDerivLogSpec⟩ := deriv_mul_log_one_add l hN
  rw [show (fun q : ComplexVec (n + 1) => l * Real.log (1 + normSq2 (Fin.tail q))) =
    (fun x => l * Real.log (1 + x)) ∘ (fun q => normSq2 (Fin.tail q)) from rfl, hχ, hDerivNormSq, hComplexDeriv, hDerivLog, hDerivLogSpec]
  have hP : ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2 ≤ normSq2 (Fin.tail q) * normSq2 (Fin.tail v) := by
    have := norm_sq_sum_mul_le (fun i => star (Fin.tail q i)) (Fin.tail v)
    simpa [dotProduct, normSq2, norm_star] using this
  set N := normSq2 (Fin.tail q)
  set V := normSq2 (Fin.tail v)
  set P := ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2
  have key : l * (1 / (1 + N)) * V + l * (-1 / (1 + N) ^ 2) * P - l * V / (1 + N) ^ 2 =
      l * (N * V - P) / (1 + N) ^ 2 := by
    field_simp; ring
  have : 0 ≤ l * (N * V - P) / (1 + N) ^ 2 :=
    div_nonneg (mul_nonneg hl.le (sub_nonneg.2 hP)) (by positivity)
  linarith

private lemma continuous_tail : Continuous (Fin.tail : ComplexVec (n + 1) → ComplexVec n) := by
  rw [← coe_tailCLM]; exact tailCLM.continuous

private lemma dbar_comp_tail {g : ComplexVec n → ℂ} {q : ComplexVec (n + 1)} (hg : DifferentiableAt ℝ g (Fin.tail q))
    (v : ComplexVec (n + 1)) : wirtingerDbar (fun q => g (Fin.tail q)) q v = wirtingerDbar g (Fin.tail q) (Fin.tail v) := by
  have hfd := fderiv_comp q hg ((tailCLM.restrictScalars ℝ).differentiableAt)
  rw [show fderiv ℝ (Fin.tail : ComplexVec (n + 1) → ComplexVec n) q = tailCLM.restrictScalars ℝ by
    rw [← coe_tailCLM_restrictScalars]; exact (tailCLM.restrictScalars ℝ).fderiv] at hfd
  simp only [wirtingerDbar]
  erw [hfd]
  rfl

theorem weighted_tuple_bound_on_branch (hL : leviFormCalculus) {Ω : Set (ComplexVec (n + 1))} (hOmegaOpen5 : IsOpen Ω) {root : ComplexVec (n + 1) → ℂ}
    (hRootCont : ContinuousOn root Ω) {U : Set (ComplexVec n)} (hUo : IsOpen U) {t : ComplexVec n → ℂ} (ht : ContinuousOn t U)
    (heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q'))
    {y₀ : ComplexVec n} {r : ℝ} (hU : closedBall y₀ r ⊆ U) {g : ComplexVec n → ℂ} (hg : isTestFunctionOn (ball y₀ r) g) {l : ℝ}
    (hl : 0 < l) :
    Dominated Ω ({q : ComplexVec (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q => g (Fin.tail q))
      ({q : ComplexVec (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q =>
        (1 + normSq2 (Fin.tail q)) ^ 2 / l * normSq2 fun j => wirtingerDbar g (Fin.tail q) (restrictToVar j))
      fun q => l * Real.log (1 + normSq2 (Fin.tail q)) := by
  have hgSmooth : ContDiff ℝ ∞ g := hg.1
  have hgSupport : tsupport g ⊆ closedBall y₀ r := hg.2.2.trans ball_subset_closedBall
  have hg0 : ∀ ξ, ξ ∉ closedBall y₀ r → g ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun h => hξ (hgSupport h)
  have hDbarOutside : ∀ ξ, ξ ∉ closedBall y₀ r → ∀ v, wirtingerDbar g ξ v = 0 := by
    intro ξ hξ v
    have : fderiv ℝ g ξ = 0 := by
      by_contra h
      exact hξ (hgSupport (support_fderiv_subset ℝ h))
    simp [wirtingerDbar, this]
  set S : Set (ComplexVec (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with hS4
  set k : ComplexVec n → ℝ := fun ξ => (1 + normSq2 ξ) ^ 2 / l * normSq2 fun j => wirtingerDbar g ξ (restrictToVar j) with hk
  have hkOutside : ∀ ξ, ξ ∉ closedBall y₀ r → k ξ = 0 := by
    intro ξ hξ; simp [hk, hDbarOutside ξ hξ, normSq2]
  have hNormSqCont : ∀ m : ℕ, Continuous (normSq2 : ComplexVec m → ℝ) := fun m => (contDiff_normSq8 (k := 0)).continuous
  have hkCont : Continuous k := by
    have hD : ∀ j, Continuous fun ξ => wirtingerDbar g ξ (restrictToVar j) := by
      intro j
      have hfc := hgSmooth.continuous_fderiv (by simp)
      simp only [wirtingerDbar]
      fun_prop
    have hN : Continuous fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j) := by
      simp only [normSq2]; fun_prop
    simp only [hk]
    exact (((continuous_const.add (hNormSqCont n)).pow 2).div_const l).mul hN
  have hloc : ∀ q ∈ Ω,
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] (fun q => g (Fin.tail q)) ∧
        (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] (fun q => k (Fin.tail q))) ∨
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] 0 ∧ (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] 0) := by
    intro q hq
    by_cases hqMem17 : q ∈ S
    · left
      have hEventually40 : ∀ᶠ q' in 𝓝 q, q' ∈ S := by
        filter_upwards [heq q hq hqMem17.1 hqMem17.2,
          continuous_tail.continuousAt.preimage_mem_nhds (hUo.mem_nhds hqMem17.1)] with q' h1 h2
        exact ⟨h2, h1⟩
      constructor <;> filter_upwards [hEventually40] with q' hq' <;> simp [Set.indicator_of_mem hq']
    · right
      by_cases hTailMem2 : Fin.tail q ∈ U
      · have hRootNe : root q ≠ t (Fin.tail q) := fun h => hqMem17 ⟨hTailMem2, h⟩
        have hc : ContinuousAt (fun q' => root q' - t (Fin.tail q')) q :=
          (hRootCont.continuousAt (hOmegaOpen5.mem_nhds hq)).sub
            ((ht.continuousAt (hUo.mem_nhds hTailMem2)).comp continuous_tail.continuousAt)
        have hEventually40 : ∀ᶠ q' in 𝓝 q, q' ∉ S := by
          filter_upwards [hc.eventually_ne (sub_ne_zero.2 hRootNe)] with q' h hS'
          exact h (sub_eq_zero.2 hS'.2)
        constructor <;> filter_upwards [hEventually40] with q' hq' <;> simp [Set.indicator_of_notMem hq']
      · have hTailNotMem : Fin.tail q ∉ closedBall y₀ r := fun h => hTailMem2 (hU h)
        have hEventually40 : ∀ᶠ q' in 𝓝 q, (Fin.tail q' : ComplexVec n) ∉ closedBall y₀ r :=
          continuous_tail.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hTailNotMem)
        constructor <;> filter_upwards [hEventually40] with q' hq' <;>
          by_cases h : q' ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, hg0 _ hq', hkOutside _ hq']
  have hgt : ContDiff ℝ ∞ fun q : ComplexVec (n + 1) => g (Fin.tail q) :=
    hgSmooth.comp (tailCLM.restrictScalars ℝ).contDiff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hloc q hq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (hgt.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
    · exact (contDiff_const.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
  · refine ContDiff.contDiffOn ?_
    refine contDiff_const.mul (ContDiff.log (contDiff_const.add
      (contDiff_normSq8.comp (tailCLM.restrictScalars ℝ).contDiff)) fun q => ?_)
    have : 0 ≤ normSq2 (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    change 1 + normSq2 (Fin.tail q) ≠ 0
    positivity
  · intro q hq
    rcases hloc q hq with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ((hkCont.comp continuous_tail).continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
    · exact (continuous_const.continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
  · intro q hq
    have hN : 0 ≤ normSq2 (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    have hkNonneg : 0 ≤ k (Fin.tail q) := by
      simp only [hk]
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    refine ⟨Set.indicator_nonneg (fun q' _ => ?_) q, fun v => ⟨?_, ?_⟩⟩
    · have : 0 ≤ normSq2 (Fin.tail q') := Finset.sum_nonneg fun _ _ => by positivity
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hV : 0 ≤ normSq2 (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
      exact le_trans (by positivity) (levi_log_one_add_sq_norm_ge hL hl q v)
    · rcases hloc q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : wirtingerDbar (S.indicator fun q => g (Fin.tail q)) q v = wirtingerDbar g (Fin.tail q) (Fin.tail v) := by
          rw [← dbar_comp_tail (hgSmooth.differentiable (by simp)).differentiableAt v]
          simp only [wirtingerDbar, h1.fderiv_eq]
        rw [hd, h2.eq_of_nhds]
        refine (norm_sq_dbar_le g (Fin.tail q) (Fin.tail v)).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (levi_log_one_add_sq_norm_ge hL hl q v) hkNonneg)
        simp only [hk]
        field_simp
      · have hd : wirtingerDbar (S.indicator fun q => g (Fin.tail q)) q v = 0 := by
          simp only [wirtingerDbar, h1.fderiv_eq]; simp
        rw [hd, h2.eq_of_nhds]
        simp

end ArithmeticCore.Hyperbolic2.BranchWeightedTupleBound
