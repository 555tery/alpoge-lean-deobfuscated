/- Reading edition
Rescales a unit ball mass estimate to bound the integral of exp(S − W) on a smaller ball
using a Levi upper bound and a center gap condition.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.B.BallCoveringByRescaling
import P.Hyperbolicity.S.SubmeanStabilityUnderLeviPositiveAddition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.RescaledMassEstimates

open ArithmeticCore.Hyperbolic2

private lemma levi_form_real_smul2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (t : ℝ) :
    leviForm2 f y (t • v) = t ^ 2 * leviForm2 f y v := by
  unfold leviForm2
  have h1 : (I • (t • v)) = t • (I • v) := smul_comm I t v
  rw [h1]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma levi_affine_combination {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (α β γ : ℝ) (v : E) :
    leviForm2 (fun x => α * f x + β * g x + γ) y v = α * leviForm2 f y v + β * leviForm2 g y v := by
  have hfe : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hControl4 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun x => α * f x + β * g x + γ) =ᶠ[𝓝 y]
      fun x => α • fderiv ℝ f x + β • fderiv ℝ g x := by
    filter_upwards [hfe, hControl4] with x hx1 hx2
    rw [fderiv_add_const]
    exact ((hx1.hasFDerivAt.const_mul α).add (hx2.hasFDerivAt.const_mul β)).fderiv
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold leviForm2
  have h2 : HasFDerivAt (fun x => α • fderiv ℝ f x + β • fderiv ℝ g x)
      (α • fderiv ℝ (fderiv ℝ f) y + β • fderiv ℝ (fderiv ℝ g) y) y :=
    (hf1.hasFDerivAt.const_smul α).add (hg1.hasFDerivAt.const_smul β)
  rw [heq.fderiv_eq, h2.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sq_norm_real_smul_le {n : ℕ} (y : ComplexVec n) (t R : ℝ) (hy : ‖y‖ ≤ R) :
    normSq2 (t • y) ≤ t ^ 2 * (n * R ^ 2) := by
  unfold normSq2
  have h : ∀ i, ‖(t • y) i‖ ^ 2 ≤ t ^ 2 * R ^ 2 := by
    intro i
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm y i).trans hy) 2) (sq_nonneg t)
  calc ∑ i, ‖(t • y) i‖ ^ 2 ≤ ∑ _i : Fin n, t ^ 2 * R ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = t ^ 2 * (n * R ^ 2) := by simp; ring

private lemma cont_diff_norm_sq2 {n : ℕ} : ContDiff ℝ 2 (normSq2 : ComplexVec n → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem lintegral_exp_sub_le_of_unit_mass (hL : leviFormCalculus) (hP : viscosityPshEquivalence) {n : ℕ} {κ : ℝ} {C : NNReal}
    (hE : ∀ k : ComplexVec n → ℝ, isPlurisubharmonic (ball 0 4) k → (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 →
      mass2 (ball 0 1) 1 k ≤ C)
    {W S : ComplexVec n → ℝ} {a : ComplexVec n} {s L : ℝ} (hs : 0 < s) (hLNonneg27 : 0 ≤ L)
    (hW : isPlurisubharmonic (ball a (8 * s)) W)
    (hS : ∀ z ∈ ball a (8 * s), ContDiffAt ℝ ∞ S z ∧ ∀ u, leviForm2 S z u ≤ L * normSq2 u)
    (hWLeS : ∀ z ∈ ball a (8 * s), W z ≤ S z) (ha : S a - W a + 64 * n * L * s ^ 2 ≤ κ) :
    ∫⁻ z in ball a (2 * s), ENNReal.ofReal (Real.exp (S z - W z)) ≤
      ENNReal.ofReal ((2 * s) ^ (2 * n)) * C := by
  set t : ℝ := 2 * s with htDef
  have ht : 0 < t := by positivity
  set c : ℝ := 64 * n * L * s ^ 2 with hcDef
  set hSegment : ComplexVec n → ComplexVec n := fun ζ => a + t • ζ with hAffineDef
  have hAffineCont : Continuous hSegment := continuous_const.add (continuous_const_smul t)
  have hAffineMaps : ∀ ζ ∈ ball (0 : ComplexVec n) 4, hSegment ζ ∈ ball a (8 * s) := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ ⊢
    rw [sub_zero] at hζ
    simp only [hSegment, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  have hAffineEq : hSegment = fun ζ => a + (t : ℂ) • ζ := by
    funext ζ; simp [hSegment, Complex.coe_smul]
  have hAffineDeriv : ∀ ζ, HasFDerivAt (𝕜 := ℂ) hSegment ((t : ℂ) • ContinuousLinearMap.id ℂ (ComplexVec n)) ζ := by
    intro ζ
    rw [hAffineEq]
    exact ((hasFDerivAt_id ζ).const_smul (t : ℂ)).const_add a
  have hAffineAnalytic : ∀ ζ, AnalyticAt ℂ hSegment ζ := by
    intro ζ
    rw [hAffineEq]
    exact analyticAt_const.add
      (((t : ℂ) • ContinuousLinearMap.id ℂ (ComplexVec n)).analyticAt ζ)
  have hFDerivEq : ∀ ζ v, fderiv ℂ hSegment ζ v = t • v := by
    intro ζ v
    rw [(hAffineDeriv ζ).fderiv]
    simp [Complex.coe_smul]
  set W' : ComplexVec n → ℝ := fun ζ => W (hSegment ζ) with hWDef
  have hW' : isPlurisubharmonic (ball 0 4) W' := by
    obtain ⟨⟨hUSC, hbdd⟩, hIntegralZero⟩ := hW
    refine ⟨⟨hUSC.comp hAffineCont.continuousOn hAffineMaps, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨b, hb⟩ := hbdd (hSegment y) (hAffineMaps y hy)
      exact ⟨b, (hAffineCont.tendsto y).eventually hb⟩
    · intro y v hWitness
      have key : ∀ ζ : ℂ, hSegment (y + ζ • v) = hSegment y + ζ • (t • v) := by
        intro ζ
        simp only [hSegment, smul_add, add_assoc, smul_comm t ζ v]
      have := hIntegralZero (hSegment y) (t • v) (fun ζ hζ => by rw [← key]; exact hAffineMaps _ (hWitness ζ hζ))
      simpa only [W', key] using this
  set G : ComplexVec n → ℝ := fun x => -1 * S x + L * normSq2 (x - a) + -c with hGDef
  have hNormSqSmooth : ContDiff ℝ 2 (fun x : ComplexVec n => normSq2 (x - a)) :=
    cont_diff_norm_sq2.comp (contDiff_id.sub contDiff_const)
  have hGSq : ∀ x ∈ ball a (8 * s), ContDiffAt ℝ 2 G x := by
    intro x hx
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    exact ((contDiffAt_const.mul hS2).add (contDiffAt_const.mul hNormSqSmooth.contDiffAt)).add contDiffAt_const
  have hNormSqHess : ∀ x u, leviForm2 (fun x : ComplexVec n => normSq2 (x - a)) x u = normSq2 u := by
    intro x u
    have hfd : HasFDerivAt (𝕜 := ℂ) (fun x : ComplexVec n => x - a) (ContinuousLinearMap.id ℂ (ComplexVec n)) x :=
      (hasFDerivAt_id x).sub_const a
    have han : AnalyticAt ℂ (fun x : ComplexVec n => x - a) x :=
      (ContinuousLinearMap.id ℂ (ComplexVec n)).analyticAt x |>.sub analyticAt_const
    have := hL.2.1 (ComplexVec n) (ComplexVec n) normSq2 (fun x : ComplexVec n => x - a) x u
      cont_diff_norm_sq2.contDiffAt han
    rw [hfd.fderiv] at this
    simp only [ContinuousLinearMap.id_apply] at this
    rw [show (fun x : ComplexVec n => normSq2 (x - a)) = normSq2 ∘ (fun x : ComplexVec n => x - a) from rfl, this]
    exact (hL.2.2.2 n (x - a) u).1
  have hGHess : ∀ x ∈ ball a (8 * s), ∀ u, leviForm2 G x u = -1 * leviForm2 S x u + L * normSq2 u := by
    intro x hx u
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    rw [hGDef, levi_affine_combination hS2 hNormSqSmooth.contDiffAt (-1) L (-c) u, hNormSqHess]
  set Q : ComplexVec n → ℝ := fun ζ => G (hSegment ζ) with hQEq2
  have hQ : ∀ z ∈ ball (0 : ComplexVec n) 4, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ leviForm2 Q z v := by
    intro z hz
    have hx := hAffineMaps z hz
    have hAffineSmooth : ContDiff ℝ 2 hSegment := contDiff_const.add (contDiff_id.const_smul t)
    refine ⟨(hGSq _ hx).comp z hAffineSmooth.contDiffAt, fun v => ?_⟩
    · have := hL.2.1 (ComplexVec n) (ComplexVec n) G hSegment z v (hGSq _ hx) (hAffineAnalytic z)
      rw [show Q = G ∘ hSegment from rfl, this, hFDerivEq, levi_form_real_smul2, hGHess _ hx]
      have h1 := (hS _ hx).2 v
      have : 0 ≤ -1 * leviForm2 S (hSegment z) v + L * normSq2 v := by linarith
      positivity
  have hk := DiskSubmeanAddition.disk_submean_add_of_levi_nonneg hP isOpen_ball hW' hQ
  have hQuadLe : ∀ ζ ∈ ball (0 : ComplexVec n) 4, L * normSq2 (hSegment ζ - a) ≤ c := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    have h1 := sq_norm_real_smul_le ζ t 4 hζ.le
    simp only [hSegment, add_sub_cancel_left]
    calc L * normSq2 (t • ζ) ≤ L * (t ^ 2 * (n * 4 ^ 2)) := mul_le_mul_of_nonneg_left h1 hLNonneg27
      _ = c := by rw [hcDef, htDef]; ring
  have hSumEq12 : ∀ ζ, (W' + Q) ζ = W (hSegment ζ) - S (hSegment ζ) + L * normSq2 (hSegment ζ - a) - c := by
    intro ζ; simp only [Pi.add_apply, W', Q, G]; ring
  have hMass := hE (W' + Q) hk (fun y hy => by
      rw [hSumEq12]; have := hWLeS _ (hAffineMaps y hy); have := hQuadLe y hy; linarith)
    (by
      rw [hSumEq12]
      have h0 : hSegment 0 = a := by simp [hSegment]
      rw [h0, sub_self]
      have : normSq2 (0 : ComplexVec n) = 0 := by simp [normSq2]
      rw [this]; linarith)
  rw [BallCoveringByRescaling.lintegral_ball_rescale _ a ht]
  refine mul_le_mul' le_rfl (le_trans ?_ hMass)
  unfold mass2
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Pi.one_apply, one_mul, hSumEq12]
  apply Real.exp_le_exp.2
  have := hQuadLe ζ (ball_subset_ball (by norm_num) hζ)
  simp only [hSegment] at this ⊢
  linarith

end ArithmeticCore.Hyperbolic2.RescaledMassEstimates
