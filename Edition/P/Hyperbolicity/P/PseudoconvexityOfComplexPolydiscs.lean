/- Reading edition
Uses Levi form composition rules and sums of reciprocal coordinate barriers to establish
pseudoconvexity of positive-radius balls in complex coordinate space with the supremum
norm.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section
open Metric Set Filter Topology
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.PolydiscPseudoconvexity
open ArithmeticCore.Hyperbolic2

private theorem levi_form_finset_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (s : Finset ι)
    (f : ι → E → ℝ) {y : E} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) (v : E) :
    leviForm2 (fun z => ∑ i ∈ s, f i z) y v = ∑ i ∈ s, leviForm2 (f i) y v := by
  have hEventually51 : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, DifferentiableAt ℝ (f i) z := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [(hf i hi).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) =ᶠ[𝓝 y] fun z => ∑ i ∈ s, fderiv ℝ (f i) z := by
    filter_upwards [hEventually51] with z hz
    exact fderiv_fun_sum hz
  have h2 : fderiv ℝ (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) y = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) y := by
    rw [h1.fderiv_eq]
    exact fderiv_fun_sum fun i hi => ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  simp only [leviForm2, h2, FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

private def singletonCoordProjection {n : ℕ} (j : Fin n) : ComplexVec n →L[ℂ] ComplexVec 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj j

private theorem sq_norm_coord_projection {n : ℕ} (j : Fin n) (y : ComplexVec n) : normSq2 (singletonCoordProjection j y) = ‖y j‖ ^ 2 := by
  simp [normSq2, singletonCoordProjection]

private theorem cont_diff_sum_norm_sq4 (m : ℕ) : ContDiff ℝ ∞ (normSq2 : ComplexVec m → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem sum_norm_sq_nonneg23 {m : ℕ} (u : ComplexVec m) : 0 ≤ normSq2 u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem has_deriv_at_inv_sq_sub {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => (R ^ 2 - s)⁻¹) ((R ^ 2 - t) ^ 2)⁻¹ t := by
  have h := ((hasDerivAt_id t).const_sub (R ^ 2)).inv (sub_ne_zero.2 (ne_of_gt ht))
  convert h using 1
  · ext s
    simp
  · simp

private theorem has_deriv_at_inv_sq_sub_sq {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => ((R ^ 2 - s) ^ 2)⁻¹) (2 * (R ^ 2 - t) / ((R ^ 2 - t) ^ 2) ^ 2) t := by
  have hNonzero : (R ^ 2 - t) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt ht))
  have h1 : HasDerivAt (fun s => R ^ 2 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (R ^ 2)
  have h3 := (h1.pow 2).inv hNonzero
  convert h3 using 1
  norm_num

private theorem deriv_inv_sq_sub_nonneg {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (fun s => (R ^ 2 - s)⁻¹) t := by
  rw [(has_deriv_at_inv_sq_sub ht).deriv]
  positivity

private theorem second_deriv_inv_sq_sub_nonneg {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (deriv fun s => (R ^ 2 - s)⁻¹) t := by
  have hEventually51 : deriv (fun s => (R ^ 2 - s)⁻¹) =ᶠ[𝓝 t] fun s => ((R ^ 2 - s) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (has_deriv_at_inv_sq_sub hs).deriv
  rw [hEventually51.deriv_eq, (has_deriv_at_inv_sq_sub_sq ht).deriv]
  have : 0 < R ^ 2 - t := sub_pos.2 ht
  positivity

theorem is_pseudoconvex_domain_ball (hL : leviFormCalculus) {n : ℕ} {R : ℝ} (hR : 0 < R) :
    isPseudoconvexDomain (ball (0 : ComplexVec n) R) := by
  obtain ⟨-, hcomp, hchain, hSqAux⟩ := hL
  set χ : ℝ → ℝ := fun s => (R ^ 2 - s)⁻¹ with hχ
  set f : Fin n → ComplexVec n → ℝ := fun j => normSq2 ∘ singletonCoordProjection j with hf
  have hValEq17 : ∀ j y, f j y = ‖y j‖ ^ 2 := fun j y => sq_norm_coord_projection j y
  have hSmoothFamily : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    (cont_diff_sum_norm_sq4 1).comp ((singletonCoordProjection j).contDiff.restrict_scalars ℝ)
  have hlt : ∀ y ∈ ball (0 : ComplexVec n) R, ∀ j, f j y < R ^ 2 := by
    intro y hy j
    rw [hValEq17]
    have h1 : ‖y j‖ < R := lt_of_le_of_lt (norm_le_pi_norm y j) (by simpa using hy)
    exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
  have hChiSmoothAt : ∀ t, t < R ^ 2 → ContDiffAt ℝ ∞ χ t := fun t ht =>
    (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (ne_of_gt ht))
  have hPointwise : ∀ y ∈ ball (0 : ComplexVec n) R, ∀ j, ContDiffAt ℝ ∞ (χ ∘ f j) y := fun y hy j =>
    (hChiSmoothAt _ (hlt y hy j)).comp y (hSmoothFamily j).contDiffAt
  refine ⟨isOpen_ball, fun y => ∑ j, (χ ∘ f j) y, ?_, ?_, ?_⟩
  · intro y hy
    exact (ContDiffAt.sum fun j _ => hPointwise y hy j).contDiffWithinAt
  · intro y hy v
    rw [levi_form_finset_sum Finset.univ (fun j => χ ∘ f j) (fun j _ => (hPointwise y hy j).of_le (by simp))]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hchain (ComplexVec n) χ (f j) y v ((hSmoothFamily j).contDiffAt.of_le (by simp))
      ((hChiSmoothAt _ (hlt y hy j)).of_le (by simp))]
    have hLevi : 0 ≤ leviForm2 (f j) y v := by
      rw [hf, hcomp (ComplexVec n) (ComplexVec 1) normSq2 (singletonCoordProjection j) y v ((cont_diff_sum_norm_sq4 1).contDiffAt.of_le (by simp))
        ((singletonCoordProjection j).analyticAt y), (hSqAux 1 _ _).1]
      exact sum_norm_sq_nonneg23 _
    have := deriv_inv_sq_sub_nonneg (hlt y hy j)
    have := second_deriv_inv_sq_sub_nonneg (hlt y hy j)
    positivity
  · intro a
    set A := max a 1 with hA
    set r := Real.sqrt (R ^ 2 - A⁻¹) with hr
    have hAPos : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hrR : r < R := (Real.sqrt_lt' hR).2 (by have := inv_pos.2 hAPos; linarith)
    have hsub : {y ∈ ball (0 : ComplexVec n) R | ∑ j, (χ ∘ f j) y ≤ a} ⊆ closedBall 0 r := by
      rintro y ⟨hy, hya⟩
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      have hpos : ∀ k, 0 < R ^ 2 - f k y := fun k => sub_pos.2 (hlt y hy k)
      have hle : (χ ∘ f j) y ≤ A := by
        refine le_trans ?_ (le_trans hya (le_max_left _ _))
        exact Finset.single_le_sum (f := fun k => (χ ∘ f k) y)
          (fun k _ => inv_nonneg.2 (hpos k).le) (Finset.mem_univ j)
      have h2 : A⁻¹ ≤ R ^ 2 - f j y := by
        have := (inv_le_comm₀ (hpos j) hAPos).1 hle
        exact this
      rw [hValEq17] at h2
      have h3 := Real.abs_le_sqrt (x := ‖y j‖) (y := R ^ 2 - A⁻¹) (by linarith)
      rwa [abs_of_nonneg (norm_nonneg _)] at h3
    have hcont : ContinuousOn (fun y => ∑ j, (χ ∘ f j) y) (closedBall (0 : ComplexVec n) r) := by
      intro y hy
      have hy' : y ∈ ball (0 : ComplexVec n) R := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR)
      exact (ContDiffAt.sum fun j _ => hPointwise y hy' j).continuousAt.continuousWithinAt
    have hclosed := hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic (t := Iic a)
    refine (isCompact_closedBall (0 : ComplexVec n) r).of_isClosed_subset ?_ ?_
    · convert hclosed using 1
      ext y
      constructor
      · intro hy
        exact ⟨hsub hy, hy.2⟩
      · rintro ⟨hy, hya⟩
        exact ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR), hya⟩
    · exact hsub

end ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.PolydiscPseudoconvexity
