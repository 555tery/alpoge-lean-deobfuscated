/- Reading edition
Uses Levi form identities and a plurisubharmonicity criterion to prove that a quadratic
correction makes a weighted squared holomorphic norm plurisubharmonic under an upper Levi
bound.
-/

import P.Hyperbolicity.L.LeviComparisonAndDbarEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.WeightedHolomorphicNorms

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.LeviComparisonAndDbar

variable {n : ℕ}

theorem cont_diff_sum_norm_sq3 : ContDiff ℝ ∞ (fun v : ComplexVec n => normSq2 v) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem usc_locally_bounded_of_continuous_on {Ω : Set (ComplexVec n)} {w : ComplexVec n → ℝ} (hOpen20 : IsOpen Ω)
    (hw : ContinuousOn w Ω) : IsExpBounded2 Ω w := by
  refine ⟨hw.upperSemicontinuousOn, fun y hy => ⟨w y - 1, ?_⟩⟩
  exact ((hw.continuousAt (hOpen20.mem_nhds hy)).eventually (lt_mem_nhds (sub_one_lt (w y)))).mono
    fun z hz => hz.le

theorem psh_of_smooth_levi_nonneg (hP : viscosityPshEquivalence) {Ω : Set (ComplexVec n)} {w : ComplexVec n → ℝ} (hOpen20 : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hFormNonneg2 : ∀ y ∈ Ω, ∀ u, 0 ≤ leviForm2 w y u) : isPlurisubharmonic Ω w := by
  refine (hP n Ω w hOpen20 (usc_locally_bounded_of_continuous_on hOpen20 hw.continuousOn)).1 ?_
  intro y hy ψ hψ hmax u
  have hwy : ContDiffAt ℝ 2 w y := (hw.contDiffAt (hOpen20.mem_nhds hy)).of_le (by simp)
  exact (hFormNonneg2 y hy u).trans (levi_le_of_is_local_max_sub hwy (hψ.contDiffAt.of_le (by simp)) hmax u)

theorem levi_sq_norm_sub (hL : leviFormCalculus) (y x u : ComplexVec n) : leviForm2 (fun z => normSq2 (z - y)) x u = normSq2 u := by
  have h := hL.2.1 (ComplexVec n) (ComplexVec n) normSq2 (fun z => z - y) x u
    ((cont_diff_sum_norm_sq3 (n := n)).contDiffAt.of_le (by simp)) (analyticAt_id.sub analyticAt_const)
  have hd : fderiv ℂ (fun z : ComplexVec n => z - y) x = ContinuousLinearMap.id ℂ (ComplexVec n) := by
    rw [fderiv_sub_const, fderiv_fun_id]
  rw [hd] at h
  simpa [Function.comp_def, hL.2.2.2 n] using h

theorem norm_star_dot_product_sq_le_sum_norm_sq_mul (x u : ComplexVec n) : ‖star x ⬝ᵥ u‖ ^ 2 ≤ normSq2 x * normSq2 u := by
  have h1 : ‖star x ⬝ᵥ u‖ ≤ ∑ i, ‖x i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : (∑ i, ‖x i‖ * ‖u i‖) ^ 2 ≤ normSq2 x * normSq2 u := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => ‖x i‖) (fun i => ‖u i‖)
    simpa [normSq2] using this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3

theorem levi_log_sq_norm_add_sq_nonneg (hL : leviFormCalculus) {ε : ℝ} (hε : 0 < ε) (x u : ComplexVec n) :
    0 ≤ leviForm2 (fun z => Real.log (normSq2 z + ε ^ 2)) x u := by
  have hN : 0 ≤ normSq2 x := Finset.sum_nonneg fun i _ => by positivity
  have hpos : 0 < normSq2 x + ε ^ 2 := by positivity
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => Real.log (t + ε ^ 2)) (normSq2 x) :=
    (Real.contDiffAt_log.mpr hpos.ne').comp (normSq2 x) (contDiffAt_id.add contDiffAt_const)
  have h := hL.2.2.1 (ComplexVec n) (fun t : ℝ => Real.log (t + ε ^ 2)) normSq2 x u
    ((cont_diff_sum_norm_sq3 (n := n)).contDiffAt.of_le (by simp)) hχ
  have hDerivLog : deriv (fun t : ℝ => Real.log (t + ε ^ 2)) = fun t => (t + ε ^ 2)⁻¹ := by
    funext t
    rw [deriv_comp_add_const, Real.deriv_log]
  have hDeriv2Log : deriv (deriv fun t : ℝ => Real.log (t + ε ^ 2)) (normSq2 x) = -((normSq2 x + ε ^ 2) ^ 2)⁻¹ := by
    rw [hDerivLog, deriv_comp_add_const, deriv_inv]
  rw [show (fun z => Real.log (normSq2 z + ε ^ 2)) = (fun t : ℝ => Real.log (t + ε ^ 2)) ∘ normSq2 from rfl, h,
    hDeriv2Log, hDerivLog, (hL.2.2.2 n x u).1, (hL.2.2.2 n x u).2]
  have hcs := norm_star_dot_product_sq_le_sum_norm_sq_mul x u
  have hu : 0 ≤ normSq2 u := Finset.sum_nonneg fun i _ => by positivity
  have key : normSq2 x * normSq2 u ≤ (normSq2 x + ε ^ 2) * normSq2 u := by nlinarith
  rw [neg_mul, ← sub_eq_add_neg, sub_nonneg]
  calc ((normSq2 x + ε ^ 2) ^ 2)⁻¹ * ‖star x ⬝ᵥ u‖ ^ 2 ≤ ((normSq2 x + ε ^ 2) ^ 2)⁻¹ * ((normSq2 x + ε ^ 2) * normSq2 u) :=
        mul_le_mul_of_nonneg_left (hcs.trans key) (by positivity)
    _ = (normSq2 x + ε ^ 2)⁻¹ * normSq2 u := by field_simp

theorem levi_form_congr_of_eventually_eq4 {f₁ f₂ : ComplexVec n → ℝ} {y : ComplexVec n} (h : f₁ =ᶠ[𝓝 y] f₂) (u : ComplexVec n) :
    leviForm2 f₁ y u = leviForm2 f₂ y u := by
  unfold leviForm2
  rw [h.fderiv.fderiv_eq]

private def complexToOneSpace : ℂ →L[ℂ] ComplexVec 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

theorem levi_form_log_norm_sq_eq_zero (hL : leviFormCalculus) {w : ℂ} (hw : w ≠ 0) (c : ℂ) :
    leviForm2 (fun z : ℂ => Real.log (‖z‖ ^ 2)) w c = 0 := by
  set ι := complexToOneSpace
  have hN : (fun z : ℂ => ‖z‖ ^ 2) = normSq2 ∘ ι := by
    funext z
    simp [normSq2, ι, complexToOneSpace]
  have hFormNonneg2 : leviForm2 (fun z : ℂ => ‖z‖ ^ 2) w c = ‖c‖ ^ 2 := by
    rw [hN, hL.2.1 ℂ (ComplexVec 1) normSq2 ι w c ((cont_diff_sum_norm_sq3 (n := 1)).contDiffAt.of_le (by simp))
      (ι.analyticAt w), ι.fderiv, (hL.2.2.2 1 (ι w) (ι c)).1]
    simp [normSq2, ι, complexToOneSpace]
  have hG : Differentiable ℝ (fun p : ComplexVec 1 => (normSq2 p : ℂ)) :=
    (ofRealCLM.contDiff.comp (cont_diff_sum_norm_sq3 (n := 1))).differentiable (by simp)
  have hKernelEq : exists_conjugating (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) w c = star (ι w) ⬝ᵥ ι c := by
    rw [← (hL.2.2.2 1 (ι w) (ι c)).2]
    have hcomp : (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) = (fun p : ComplexVec 1 => (normSq2 p : ℂ)) ∘ (ι.restrictScalars ℝ) := by
      funext z
      simp [normSq2, ι, complexToOneSpace]
    unfold exists_conjugating
    rw [hcomp, fderiv_comp w (hG _) (ι.restrictScalars ℝ).differentiableAt, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      map_smul]
  have hNormSqMul : ‖star (ι w) ⬝ᵥ ι c‖ ^ 2 = ‖w‖ ^ 2 * ‖c‖ ^ 2 := by
    simp [dotProduct, ι, complexToOneSpace, mul_pow]
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have h := hL.2.2.1 ℂ Real.log (fun z : ℂ => ‖z‖ ^ 2) w c ((contDiff_norm_sq ℂ).contDiffAt)
    (Real.contDiffAt_log.mpr hpos.ne')
  rw [show (fun z : ℂ => Real.log (‖z‖ ^ 2)) = Real.log ∘ (fun z : ℂ => ‖z‖ ^ 2) from rfl, h, hFormNonneg2]
  rw [hKernelEq, hNormSqMul, Real.deriv_log', deriv_inv]
  field_simp
  ring

theorem psh_weighted_holomorphic_norm_sq (hL : leviFormCalculus) (hH : holomorphicMeanValueAndMontel) (hP : viscosityPshEquivalence) {Ω : Set (ComplexVec n)}
    (hOpen20 : IsOpen Ω) {h : ComplexVec n → ℂ} (hh : DifferentiableOn ℂ h Ω) {v : ComplexVec n → ℝ}
    (hWitness : ContDiffOn ℝ ∞ v Ω) {Λ : ℝ} (hΛ : ∀ x ∈ Ω, ∀ u, leviForm2 v x u ≤ Λ * normSq2 u) (y : ComplexVec n) :
    isPlurisubharmonic Ω (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * normSq2 (z - y))) := by
  have han : AnalyticOnNhd ℂ h Ω := ((hH n Ω hOpen20).1 h hh).1
  have hContDiffOnH : ContDiffOn ℝ ∞ h Ω := fun z hz =>
    ((han z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hContDiffShift : ContDiff ℝ ∞ (fun z : ComplexVec n => normSq2 (z - y)) := cont_diff_sum_norm_sq3.comp (contDiff_id.sub contDiff_const)
  have hE : ContDiffOn ℝ ∞ (fun z => -v z + Λ * normSq2 (z - y)) Ω :=
    hWitness.neg.add (contDiffOn_const.mul hContDiffShift.contDiffOn)
  have hW : ContDiffOn ℝ ∞ (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * normSq2 (z - y))) Ω :=
    ((contDiff_norm_sq ℂ).comp_contDiffOn hContDiffOnH).mul (Real.contDiff_exp.comp_contDiffOn hE)
  refine psh_of_smooth_levi_nonneg hP hOpen20 hW fun z hz u => ?_
  have hOmegaNhds : Ω ∈ 𝓝 z := hOpen20.mem_nhds hz
  have hContDiffAtProd : ContDiffAt ℝ 2 (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * normSq2 (z - y))) z :=
    (hW.contDiffAt hOmegaNhds).of_le (by simp)
  by_cases h0 : h z = 0
  · refine levi_nonneg_of_is_local_min hContDiffAtProd (Filter.Eventually.of_forall fun x => ?_) u
    dsimp only
    rw [h0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · set f₁ : ComplexVec n → ℝ := fun x => Real.log (‖h x‖ ^ 2)
    set f₂ : ComplexVec n → ℝ := fun x => (-1) * v x
    set f₃ : ComplexVec n → ℝ := fun x => Λ * normSq2 (x - y)
    have hContDiffAtH : ContDiffAt ℝ 2 h z := (hContDiffOnH.contDiffAt hOmegaNhds).of_le (by simp)
    have hpos : 0 < ‖h z‖ ^ 2 := by positivity
    have hContDiffLogNorm : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (‖w‖ ^ 2)) (h z) :=
      (Real.contDiffAt_log.mpr hpos.ne').comp (h z) (contDiff_norm_sq ℂ).contDiffAt
    have h₁ : ContDiffAt ℝ 2 f₁ z := hContDiffLogNorm.comp z hContDiffAtH
    have hContDiffAtV : ContDiffAt ℝ 2 v z := (hWitness.contDiffAt hOmegaNhds).of_le (by simp)
    have h₂ : ContDiffAt ℝ 2 f₂ z := contDiffAt_const.mul hContDiffAtV
    have h₃ : ContDiffAt ℝ 2 f₃ z := contDiffAt_const.mul (hContDiffShift.contDiffAt.of_le (by simp))
    have heq : (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * normSq2 (z - y))) =ᶠ[𝓝 z]
        Real.exp ∘ (f₁ + (f₂ + f₃)) := by
      filter_upwards [(han z hz).continuousAt.eventually_ne h0] with x hx
      have hx2 : 0 < ‖h x‖ ^ 2 := by positivity
      simp only [Function.comp_apply, Pi.add_apply, f₁, f₂, f₃, Real.exp_add, Real.exp_log hx2]
      congr 2
      ring_nf
    rw [levi_form_congr_of_eventually_eq4 heq u, hL.2.2.1 (ComplexVec n) Real.exp (f₁ + (f₂ + f₃)) z u (h₁.add (h₂.add h₃)) Real.contDiff_exp.contDiffAt,
      Real.deriv_exp, Real.deriv_exp, levi_form_add5 (g := f₂ + f₃) h₁ (h₂.add h₃), levi_form_add5 h₂ h₃]
    have l₁ : leviForm2 f₁ z u = 0 := by
      rw [show f₁ = (fun w : ℂ => Real.log (‖w‖ ^ 2)) ∘ h from rfl,
        hL.2.1 (ComplexVec n) ℂ _ h z u hContDiffLogNorm (han z hz), levi_form_log_norm_sq_eq_zero hL h0]
    have l₂ : leviForm2 f₂ z u = -leviForm2 v z u := by
      rw [levi_form_const_mul4 hContDiffAtV]; ring
    have l₃ : leviForm2 f₃ z u = Λ * normSq2 u := by
      rw [levi_form_const_mul4 (hContDiffShift.contDiffAt.of_le (by simp)), levi_sq_norm_sub hL]
    rw [l₁, l₂, l₃]
    have := hΛ z hz u
    have hex := Real.exp_pos ((f₁ + (f₂ + f₃)) z)
    have : 0 ≤ Real.exp ((f₁ + (f₂ + f₃)) z) * (0 + (-leviForm2 v z u + Λ * normSq2 u)) :=
      mul_nonneg hex.le (by linarith)
    nlinarith [sq_nonneg ‖exists_conjugating (fun x => (((f₁ + (f₂ + f₃)) x : ℝ) : ℂ)) z u‖]

end ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.WeightedHolomorphicNorms
